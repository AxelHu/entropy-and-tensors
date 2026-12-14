import SliceDescent.Division

/-! Isolate two slots of a field multiplication block. -/
namespace SliceDescent
open Finset Module
noncomputable section
variable {I : Type*} [Fintype I] [DecidableEq I] {p q : I} {n : ℕ}

def rest (p q : I) := (univ.erase p).erase q
lemma mem_rest {i : I} : i ∈ rest p q ↔ i ≠ q ∧ i ≠ p := by simp [rest]
def fork (p q : I) {A : Type*} (x : I → A) (u v : A) (i : I) :=
  if i = p then u else if i = q then v else x i

lemma fork_at {A : Type*} (x : I → A) (u v : A) {i : I} (hi : i ∈ rest p q) :
    fork p q x u v i = x i := by simp [fork,(mem_rest.mp hi).1,(mem_rest.mp hi).2]

lemma split_slots {A : Type*} [AddCommMonoid A] (hp : p ≠ q) (z : I → A) :
    ∑ i, z i = z p + z q + ∑ i ∈ rest p q, z i := by
  rw [add_assoc,rest,add_sum_erase _ z (mem_erase.mpr ⟨Ne.symm hp,mem_univ _⟩),
    add_sum_erase _ z (mem_univ _)]

lemma fork_sum {A : Type*} [AddCommMonoid A] (hp : p ≠ q) (z : I → A) (u v : A) :
    ∑ i, fork p q z u v i = u + v + ∑ i ∈ rest p q, z i := by
  rw [split_slots hp, show fork p q z u v p = u by simp [fork],
    show fork p q z u v q = v by simp [fork,hp.symm]]
  congr 1
  exact sum_congr rfl fun _ hi => fork_at z u v hi

variable {K L : Type*} [Field K] [Field L] [Algebra K L] [FiniteDimensional K L]

theorem field_block {ℓ : L →ₗ[K] K} (hℓ : ℓ ≠ 0) (f : I → (L ≃ₐ[K] L))
    (hp : p ≠ q) (U : I → Submodule K L) (hs : ∀ i ∈ rest p q, U i ≠ ⊥)
    (h : ∀ x : I → L, (∀ i, x i ∈ U i) → ℓ (∏ i, f i (x i)) = 0) :
    finrank K L ≤ cod (U p) + cod (U q) := by
  have hx (i : I) : ∃ x : L, x ∈ U i ∧ (i ∈ rest p q → x ≠ 0) := by
    by_cases hi : i ∈ rest p q
    · obtain ⟨x,hm,hn⟩ := (Submodule.ne_bot_iff _).mp (hs i hi)
      exact ⟨x,hm,fun _ => hn⟩
    · exact ⟨0,(U i).zero_mem,fun h' => (hi h').elim⟩
  choose x hx hn using hx
  have tn : (∏ i ∈ rest p q, f i (x i)) ≠ 0 := prod_ne_zero_iff.mpr fun i hi =>
    (map_ne_zero_iff _ (f i).injective).mpr (hn i hi)
  apply division hℓ (f p) (f q) tn
  intro u hu v hv
  let z := fork p q x u v
  have hz : ∀ i, z i ∈ U i := by
    intro i
    dsimp only [z,fork]
    split
    · subst i; exact hu
    · split
      · subst i; exact hv
      · exact hx i
  have e : (∏ i, f i (z i)) = (f p u * f q v) * ∏ i ∈ rest p q, f i (x i) := by
    rw [mul_assoc, ← mul_prod_erase _ (fun i => f i (z i)) (mem_univ p),
      ← mul_prod_erase _ (fun i => f i (z i)) (mem_erase.mpr ⟨hp.symm,mem_univ _⟩)]
    rw [show z p = u by simp [z,fork],show z q = v by simp [z,fork,hp.symm]]
    congr 2
    exact prod_congr rfl fun i hi => by rw [show z i = x i from fork_at x u v hi]
  rw [← e]
  exact h z hz

end
end SliceDescent
