import SimilarityDimension.Monomials

/-! Dissociated scale samples from a common arithmetic dictionary. -/

noncomputable section
namespace SimilarityDimension
open Finset
open scoped Classical
open PadicOverlap PadicOverlap.Law DiagonalOverlap DiagonalDimension

open SimilarityOverlap.Scales
variable {D : Finset ℝ} {H L M : ℕ}

def evaluate (D : Finset ℝ) : (D → ℤ) →+ ℝ where
  toFun c := ∑ v : D, (c v:ℝ)*(v:ℝ)
  map_zero' := by simp
  map_add' x y := by simp [add_mul,sum_add_distrib]

lemma count_jumps {S : Finset ℕ} (v : ℕ → ℝ) (hc : ∀ i ∈ S, Comb D H (v i))
    (hp : ∀ i ∈ S, 0 < v i) (hg : ∀ i ∈ S, ∀ j ∈ S, i < j → 2*v j ≤ v i)
    (hm : S.card ≤ 2^M) (hl : H ≤ 2^L) :
    S.card ≤ (M+L+2)*D.card := by
  let T := S.image (Nat.cast : ℕ → ℤ)
  have ht : T.card = S.card := card_image_of_injective _ Nat.cast_injective
  let w (i : ℤ) := v i.toNat
  have hw : Lacunary w T := by
    constructor
    · intro i hi
      obtain ⟨j,hj,rfl⟩ := mem_image.mp hi
      simpa [w] using hp _ hj
    · intro i hi j hj hij
      obtain ⟨a,ha,rfl⟩ := mem_image.mp hi
      obtain ⟨b,hb,rfl⟩ := mem_image.mp hj
      simpa [w] using hg _ ha _ hb (by exact_mod_cast hij)
  have hh (i : ℤ) : ∃ c : D → ℤ, i ∈ T →
      evaluate D c = w i ∧ ∀ j, |c j| ≤ H := by
    by_cases hi : i ∈ T
    · obtain ⟨j,hj,rfl⟩ := mem_image.mp hi
      obtain ⟨c,hb,hv⟩ := hc _ hj
      refine ⟨fun z => c z,fun _ => ⟨?_,fun z => hb z⟩⟩
      change (∑ z : D, (c z:ℝ)*(z:ℝ)) = _
      rw [←sum_attach D (fun z => (c z:ℝ)*z)] at hv
      simpa [w] using hv
    exact ⟨0,fun he => (hi he).elim⟩
  choose c h using hh
  let A : Table w T D H := ⟨c,evaluate D,fun i hi => (h i hi).1,fun i hi => (h i hi).2⟩
  have hz := A.bound_card hw (ht.le.trans hm) hl
  rwa [ht,Fintype.card_coe] at hz

end SimilarityDimension
