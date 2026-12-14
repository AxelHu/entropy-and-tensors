import CountableCorner.Complete

/-! A small-endomorphism approximation condition on the category of
countably presented modules. Neither idempotence nor a fixed bound is
required in its definition. -/
namespace CountableCorner
open Submodule Finset
noncomputable section
universe u
variable {R : Type u} [CommRing R] {e : R}

open LayerCriterion Cardinal
variable {m I J : Ideal R} {p : R}
variable {A : Type u} [AddCommGroup A] [Module R A]

def Small (f : Module.End R A) := ∃ s : Finset A, ∀ y, f y ∈ span R (s : Set A)
def Approx (R : Type u) [CommRing R] : Prop :=
  ∀ (A : Type u) [AddCommGroup A] [Module R A], CP R A →
    ∀ x : A, ∃ f : Module.End R A, Small f ∧ f x = x

def attainable (R : Type u) [CommRing R] [Module R A] (x : A) : Ideal R where
  carrier := {a | ∃ f : Module.End R A, Small f ∧ f x = a • x}
  zero_mem' := ⟨0,⟨∅,fun _ => Submodule.zero_mem _⟩,by simp⟩
  add_mem' := by
    classical
    rintro a b ⟨f,⟨s,u⟩,l⟩ ⟨g,⟨t,v⟩,k⟩
    refine ⟨f+g,⟨s∪t,fun y => Submodule.add_mem _ ?_ ?_⟩,by
      rw [LinearMap.add_apply,l,k,add_smul]⟩
    · exact span_mono (by simpa only [coe_union] using
        (Set.subset_union_left (s := (s : Set A)) (t := (t : Set A)))) (u y)
    exact span_mono (by simpa only [coe_union] using
      (Set.subset_union_right (s := (s : Set A)) (t := (t : Set A)))) (v y)
  smul_mem' := by
    rintro r a ⟨f,⟨s,u⟩,l⟩
    exact ⟨r • f,⟨s,fun y => Submodule.smul_mem _ _ (u y)⟩,by
      rw [LinearMap.smul_apply,l,smul_eq_mul,mul_smul]⟩

lemma attain (f : Module.End R A) (b : Atlas f) (x : A) :
    ∃ g : Module.End R A, Small g ∧ g x = f x := by
  classical
  let s := (b.c x).support
  let d : ℕ → A := fun i => if i ∈ s then f (b.u i) else 0
  have k : ∀ j (r : R), r • f (b.u j) = 0 → r • d j = 0 := by
    intro j r z
    unfold d
    split
    · exact z
    exact smul_zero _
  refine ⟨b.extend d k,⟨s.image d,fun y => ?_⟩,?_⟩
  · change Finsupp.linearCombination R d (b.c y) ∈ _
    rw [Finsupp.linearCombination_apply,Finsupp.sum]
    apply Submodule.sum_mem
    intro i _
    apply Submodule.smul_mem
    by_cases l : i ∈ s
    · exact subset_span (mem_image_of_mem _ l)
    simpa only [d,if_neg l] using (span R (↑(s.image d) : Set A)).zero_mem
  change Finsupp.linearCombination R d (b.c x) = _
  rw [←b.synth x,Finsupp.linearCombination_apply,Finsupp.linearCombination_apply,
    Finsupp.sum,Finsupp.sum,map_sum]
  exact sum_congr rfl (fun i hi => by rw [map_smul,show d i = f (b.u i) from if_pos hi])

lemma LocalData.approx (h : LocalData R) : Approx R := by
  intro A _ _ a x
  have t : attainable R x = ⊤ := by
    by_contra n
    obtain ⟨m,hm,k⟩ := Ideal.exists_le_maximal _ n
    obtain ⟨e,u,⟨b⟩⟩ := h.atlas (f := LinearMap.id) Function.surjective_id a m hm
    obtain ⟨f,g,l⟩ := attain _ b x
    exact u.1 (k (show e ∈ attainable R x from ⟨f,g,l⟩))
  obtain ⟨f,g,l⟩ := (show (1:R) ∈ attainable R x by rw [t];trivial)
  exact ⟨f,g,by simpa using l⟩

end
end CountableCorner
