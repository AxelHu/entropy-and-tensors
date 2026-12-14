import CountableCorner.Combine

/-! The direct-sum assertion for all countable presentations. -/
namespace CountableCorner
open LayerCriterion Submodule Finset Cardinal
noncomputable section
universe u
variable {R A : Type u} [CommRing R] [AddCommGroup A] [Module R A] {e d : R}


def sumIdeal (R A : Type u) [CommRing R] [AddCommGroup A] [Module R A] : Ideal R where
  carrier := {a | ∃ e, e * e = e ∧ e * a = a ∧ Nonempty (Blocks e A)}
  zero_mem' := ⟨0,zero_mul _,zero_mul _,⟨Blocks.zero R A⟩⟩
  add_mem' := by
    rintro a b ⟨e,he,ea,⟨u⟩⟩ ⟨d,hd,db,⟨v⟩⟩
    refine ⟨e+(1-e)*d,?_,?_,⟨u.combine v he⟩⟩
    · linear_combination (1-d)^2*he + (1-e)*hd
    linear_combination (1-d)*ea + (1-e)*db
  smul_mem' := by
    rintro r a ⟨e,he,ea,k⟩
    exact ⟨e,he,by rw [smul_eq_mul,mul_left_comm,ea],k⟩

def CyclicSum (R : Type u) [CommRing R] : Prop :=
  ∀ (A : Type u) [AddCommGroup A] [Module R A], CP R A → Nonempty (Blocks (1:R) A)

theorem LocalData.cyclic_sum (h : LocalData R) : CyclicSum R := by
  intro A _ _ a
  have t : sumIdeal R A = ⊤ := by
    by_contra n
    obtain ⟨m,hm,k⟩ := Ideal.exists_le_maximal _ n
    obtain ⟨e,u,⟨b⟩⟩ := h.atlas (f := LinearMap.id) Function.surjective_id a m hm
    exact u.1 (k (show e ∈ sumIdeal R A from ⟨e,u.2,u.2,local_blocks u.2 b⟩))
  obtain ⟨e,_,he,l⟩ := (show (1:R) ∈ sumIdeal R A by rw [t];trivial)
  rw [mul_one] at he
  exact he ▸ l

lemma Blocks.truncate (b : Blocks (1:R) A) (x : A) :
    ∃ s : Finset b.I, ∀ t : Finset b.I, s ⊆ t → ∑ i ∈ t, b.proj i x = x := by
  classical
  have h := b.cover x
  rw [one_smul] at h
  induction h using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨i,rfl⟩ := hy
    refine ⟨{i},fun t ht => ?_⟩
    rw [Finset.sum_eq_single_of_mem i (ht (mem_singleton_self i)) (fun j _ n => b.kills j i n),
      b.fixes]
  | zero => exact ⟨∅,by simp⟩
  | add y z _ _ f g =>
    obtain ⟨s,hs⟩ := f
    obtain ⟨t,ht⟩ := g
    exact ⟨s∪t,fun u hu => by
      rw [Finset.sum_congr rfl (fun i (_ : i ∈ u) => (b.proj i).map_add y z),Finset.sum_add_distrib,
        hs _ (union_subset_iff.mp hu).1,ht _ (union_subset_iff.mp hu).2]⟩
  | smul a y _ f =>
    obtain ⟨s,hs⟩ := f
    refine ⟨s,fun u hu => ?_⟩
    simp only [map_smul,←Finset.smul_sum,hs _ hu]

lemma CyclicSum.approx (h : CyclicSum R) : Approx R := by
  classical
  intro A _ _ a x
  obtain ⟨b⟩ := h _ a
  obtain ⟨s,t⟩ := b.truncate x
  refine ⟨∑ i ∈ s,b.proj i,⟨s.image b.v,fun y => ?_⟩,by
    rw [LinearMap.sum_apply]; exact t _ (Subset.refl _)⟩
  rw [LinearMap.sum_apply]
  apply Submodule.sum_mem
  intro i hi
  have r := b.cover y
  rw [one_smul] at r
  induction r using Submodule.span_induction with
  | mem z hz =>
    obtain ⟨j,rfl⟩ := hz
    by_cases u : i = j
    · subst j
      rw [b.fixes]; exact subset_span (mem_image_of_mem _ hi)
    rw [b.kills i j u]; exact Submodule.zero_mem _
  | zero => simp
  | add _ _ _ _ f g => rw [map_add]; exact Submodule.add_mem _ f g
  | smul _ _ _ f => rw [map_smul]; exact Submodule.smul_mem _ _ f

theorem cyclic_sum (R : Type u) [CommRing R] :
    Test R ℵ₀ ↔ CountablySelfInjective R ∧ CyclicSum R :=
  ⟨fun h => ⟨((intrinsic R).mp h).1,(local_data h).cyclic_sum⟩,
    fun h => (approximation R).mpr ⟨h.1,h.2.approx⟩⟩

#print axioms cyclic_sum
end
end CountableCorner
