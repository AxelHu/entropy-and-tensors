import ExteriorEntropy.Available
import FactorialThreshold.Lifts

noncomputable section
namespace ExteriorEntropy
open Finset Function Module ExteriorSieve FactorialThreshold NullWindow
open scoped Classical

variable {K V W : Type} [Field K] [AddCommGroup V] [Module K V]
  [AddCommGroup W] [Module K W] {k h r a d n : ℕ}

variable {s t l : Finset (Submodule K V)} {A S T H U : Submodule K V}
variable {x : Dual K V} {X : Finset (Dual K V)}

lemma link_count (he : ∀ H ∈ t, H ≤ S) :
    (reduced S t).card = t.card := by
  apply card_image_of_injOn
  intro H hH U hU h
  have e := congrArg (fun Y : Submodule K S => Y.map S.subtype) h
  dsimp only at e
  rwa [cut_sub,cut_sub,inf_eq_right.mpr (he _ hH),inf_eq_right.mpr (he _ hU)] at e

variable [FiniteDimensional K V] [Finite K]

/-- The link and the surviving sites are families in the same quotient.
The link loses no sites and the survivors lose at most a half and a lift factor. -/
def hasPivot (s : Finset (Submodule K V)) (r k a : ℕ) : Prop :=
  ∃ x : Dual K V,
    let Y := reduced x.ker (avoid s x)
    let Z := reduced x.ker (through s x)
    x ≠ 0 ∧ uniform Y r ∧ uniform Z (r-1) ∧ a ≤ Z.card ∧
    s.card ≤ 2*(Nat.card K^r * Y.card) ∧ Y.card ≤ s.card ∧
    width s = width Y + 1 ∧ volume Y (k+2) + volume Z (k+1) ≤ volume s (k+2)

theorem high (hs : uniform s r) (hx : usable s x)
    (ha : a ≤ (through s x).card) (k : ℕ) :
    hasPivot s r k a := by
  obtain ⟨h0,⟨H,hH⟩,hb,hc⟩ := hx
  have hor : ∀ H ∈ through s x, H ≤ x.ker := fun _ h => (mem_filter.mp h).2
  have hoff : ∀ H ∈ avoid s x, ¬H ≤ x.ker := fun _ h => (mem_filter.mp h).2
  have h1 := point_cod h0
  have h2 : uniform (avoid s x) r := fun _ h => hs _ (mem_filter.mp h).1
  have h3 : uniform (through s x) r := fun _ h => hs _ (mem_filter.mp h).1
  have ht : common s ≤ x.ker := (common_le (mem_filter.mp hH).1).trans (hor H hH)
  have hv := pivot_bill ht (show through s x ⊆ s from filter_subset ..) hor
    (avoid_sub s x) hc k
  rw [h1,one_mul] at hv
  have hu := uniform_link h3 hor
  rw [h1] at hu
  refine ⟨x,h0,uniform_cut h2 (fun A h => projects h1 (hoff _ h)),hu,
    by rwa [link_count hor],?_,card_image_le.trans (card_le_card (avoid_sub s x)),hv⟩
  have hsum : (through s x).card + (avoid s x).card = s.card :=
    card_filter_add_card_filter_not ..
  exact le_trans (by omega : s.card ≤ 2*(avoid s x).card)
    (Nat.mul_le_mul_left _ (lifts h1 h2 hoff))

end ExteriorEntropy
end
