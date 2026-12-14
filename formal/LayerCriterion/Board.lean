import LayerCriterion.Grid
import LayerCriterion.Sparse

/-! No row/column decomposition can realize the whole board along an
infinite descending chain of principal ideals. -/
namespace LayerCriterion.Chase
open Finset Function
noncomputable section
variable {R : Type*} [CommRing R] {I J : Type*}

def Stops (R : Type*) [CommRing R] : Prop :=
  ∀ t : ℕ → R, Shrinking t → ∃ n, ∀ m, t m ∣ t n

lemma board (g h : Board → Space R Board →ₗ[R] FreeOn R Board)
    (e : ∀ i j, read j (g i (unit R j)) + read i (h j (unit R i)) = 1) :
    Stops R := by
  intro t ht
  choose n E ecount best using fun i => sparse ht (g i)
  choose m F fcount rest using fun j => sparse ht (h j)
  obtain ⟨i,j,hj,hi⟩ := escapes E F ecount fcount
  let p := max (n i) (m j)
  refine ⟨p,fun k => ?_⟩
  have a (x : R) (l : ℕ) (hl : l ≤ p) (h : t k ∣ t l*x) : t k ∣ t p*x := by
    apply dvd_trans h
    exact mul_dvd_mul_right (ht _ _ hl) x
  have q := dvd_add (a _ _ (le_max_left _ _) (best i j hj k))
    (a _ _ (le_max_right _ _) (rest j i hi k))
  rwa [← mul_add,e,mul_one] at q

end
end LayerCriterion.Chase
