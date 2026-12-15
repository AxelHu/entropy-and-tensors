import SimilarityDimension.Monomials
import DiagonalDimension.Types

/-! All degree-k products in a fixed finite alphabet form a list of polynomial size. -/

noncomputable section
namespace SimilarityDimension
open Finset
open scoped Classical
open PadicOverlap PadicOverlap.Law DiagonalOverlap DiagonalDimension

variable {D D' : Finset ℝ} {x y a : ℝ} {h k : ℕ}

def products (D : Finset ℝ) (n : ℕ) := univ.image fun w : W D n => ∏ i, (w i:ℝ)

lemma prod_extend (ha : a ∈ D) (hx : x ∈ products D k) : a*x ∈ products D (k+1) := by
  obtain ⟨w,_,rfl⟩ := mem_image.mp hx
  refine mem_image.mpr ⟨Fin.cons (⟨a,ha⟩ : D) w,mem_univ _,?_⟩
  rw [Fin.prod_univ_succ]
  simp

lemma prod_start (ha : a ∈ D) : a ∈ products D 1 := by
  exact mem_image.mpr ⟨(fun _ => ⟨a,ha⟩),mem_univ _,by simp⟩

lemma prod_size (D : Finset ℝ) (n : ℕ) : (products D n).card ≤ (n+1)^D.card := by
  let f := fun x : D → Fin (n+1) => ∏ a : D, (a:ℝ) ^ (x a).val
  refine (card_le_card (t:=univ.image f) ?_).trans (card_image_le.trans ?_)
  · intro x hx
    obtain ⟨w,_,rfl⟩ := mem_image.mp hx
    exact mem_image.mpr ⟨counts w,mem_univ _,(prod_counts w (fun a : D => (a:ℝ))).symm⟩
  simp

lemma Comb.raise {n : ℕ} (hh : Comb (products D n) h x) (ha : a ∈ D) :
    Comb (products D (n+1)) h (a*x) := hh.mul (fun _ => prod_extend ha)

end SimilarityDimension
