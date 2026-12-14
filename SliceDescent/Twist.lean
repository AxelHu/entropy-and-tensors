import SliceDescent.Grading

/-! Every simplex of individually twisted field multiplication blocks
has full slice rank over the ground field. -/
namespace SliceDescent
open Finset Module
noncomputable section
variable {I : Type*} [Fintype I] [DecidableEq I] {p q : I} {n : ℕ}
variable {K L : Type*} [Field K] [Field L] [Algebra K L]

lemma one_slot {V : Type*} [AddCommGroup V] [Module K V] {W : Type*} [Zero W]
    {T : (I → V) → W} (p : I) (h : ∀ x : I → V, x p = 0 → T x = 0) :
    sr K T ≤ finrank K V := by
  let B := fun i => if i = p then (⊥ : Submodule K V) else ⊤
  have hv : Vanish T B := by
    intro x hx
    exact h _ (by simpa [B] using hx p)
  apply (sr_le hv).trans
  rw [bill,sum_eq_single_of_mem p (mem_univ _)]
  · exact cod_le _
  · intro i _ hi; rw [show B i = ⊤ by simp [B,hi]]; simp [cod]

def twisted (n : ℕ) (ℓ : L →ₗ[K] K) (f : (I → ℕ) → I → (L ≃ₐ[K] L)) :=
  graded n (coord K n) (fun a x => ℓ (∏ i, f a i (x i)))

lemma twisted_zero (ℓ : L →ₗ[K] K) (f : (I → ℕ) → I → (L ≃ₐ[K] L)) (p : I)
    (x : I → Fin n → L) (hx : x p = 0) : twisted n ℓ f x = 0 := by
  apply sum_eq_zero
  intro a _
  dsimp only
  rw [prod_eq_zero (mem_univ p) (by rw [hx,map_zero,map_zero]),map_zero]

theorem twist_rank [FiniteDimensional K L] (hn : 0 < n) (hp : p ≠ q)
    {ℓ : L →ₗ[K] K} (hℓ : ℓ ≠ 0) (f : (I → ℕ) → I → (L ≃ₐ[K] L)) :
    sr K (twisted n ℓ f) = n * finrank K L := by
  apply le_antisymm
  · apply (one_slot p (twisted_zero ℓ f p (n:=n)) (K:=K)).trans
    rw [finrank_pi_fintype]; simp
  obtain ⟨B,hB,h⟩ := optimal K (twisted_zero ℓ f p (n:=n) 0 rfl)
  let R (i : I) := layer (coord K n) (B i)
  suffices n*finrank K L ≤ ∑ i, ∑ j ∈ range n, cod (R i j) by
    simpa [h,bill,R,coord_sum] using this
  apply triangle hp (fun i j => cod (R i j))
  intro a ha hR
  apply field_block hℓ (f a) hp (fun i => R i (a i))
  · intro i hi he
    have hc := hR i hi
    rw [he] at hc; simp [cod] at hc
  · exact isolate hn (fun a x i hi => by
      rw [prod_eq_zero (mem_univ i) (by rw [hi,map_zero]),map_zero]) hB ha

end
end SliceDescent
