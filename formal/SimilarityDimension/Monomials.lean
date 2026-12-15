import SimilarityDimension.HardFloor
import SimilarityOverlap.ScaleCount

/-! Bounded integer combinations of a common short list of monomials. -/

noncomputable section
namespace SimilarityDimension
open Finset
open scoped Classical
open PadicOverlap PadicOverlap.Law DiagonalOverlap DiagonalDimension

variable {D D' : Finset ℝ} {x y a : ℝ} {h k : ℕ}

def Comb (D : Finset ℝ) (h : ℕ) (x : ℝ) :=
  ∃ c : ℝ → ℤ, (∀ v, |c v| ≤ h) ∧ (∑ v ∈ D, (c v:ℝ)*v) = x

namespace Comb

lemma zero : Comb D h 0 := ⟨fun _ => 0,by simp,by simp⟩

lemma singleton (hx : x ∈ D) : Comb D 1 x := by
  refine ⟨fun v => if v = x then 1 else 0,fun _ => by dsimp only; split <;> simp,?_⟩
  simp [ite_mul,hx]

lemma mono (h1 : Comb D h x) (hh : h ≤ k) : Comb D k x := by
  obtain ⟨c,hc,hv⟩ := h1
  exact ⟨c,fun i => (hc i).trans (by exact_mod_cast hh),hv⟩

lemma add (h1 : Comb D h x) (h2 : Comb D k y) : Comb D (h+k) (x+y) := by
  obtain ⟨c,hc,hv⟩ := h1
  obtain ⟨b,hb,hw⟩ := h2
  refine ⟨fun v => c v+b v,fun v => ?_,?_⟩
  · rw [Nat.cast_add]
    exact (abs_add_le _ _).trans (add_le_add (hc v) (hb v))
  simp only [Int.cast_add,add_mul,sum_add_distrib,hv,hw]

lemma neg (h1 : Comb D h x) : Comb D h (-x) := by
  obtain ⟨c,hc,hv⟩ := h1
  refine ⟨fun v => -c v,fun v => by simpa using hc v,?_⟩
  simp only [Int.cast_neg,neg_mul,sum_neg_distrib,hv]

lemma sub (h1 : Comb D h x) (h2 : Comb D k y) : Comb D (h+k) (x-y) := by
  rw [sub_eq_add_neg]
  exact h1.add h2.neg

lemma mul (h1 : Comb D h x) (hh : ∀ v ∈ D, a*v ∈ D') : Comb D' h (a*x) := by
  by_cases e : a = 0
  · rw [e,zero_mul];exact zero
  obtain ⟨c,hc,hv⟩ := h1
  let d (v : ℝ) := if v/a ∈ D then c (v/a) else 0
  refine ⟨d,fun v => by unfold d;split;exact hc _;simp,?_⟩
  have hsub : D.image (a*·) ⊆ D' := image_subset_iff.mpr hh
  rw [←sum_subset hsub (f:=fun v => (d v:ℝ)*v) ?_,sum_image (mul_right_injective₀ e).injOn,
    ←hv,mul_sum]
  · refine sum_congr rfl fun v h => ?_
    simp [d,mul_div_cancel_left₀ _ e,h,mul_left_comm]
  intro v _ hn
  have h : v/a ∉ D := fun hv => hn (mem_image.mpr ⟨v/a,hv,mul_div_cancel₀ v e⟩)
  simp [d,h]

lemma addMany {I : Type*} [Fintype I] (f : I → ℝ) (hf : ∀ i, Comb D h (f i)) :
    Comb D (Fintype.card I*h) (∑ i, f i) := by
  rw [←card_univ]
  suffices ∀ S : Finset I, Comb D (S.card*h) (∑ i ∈ S, f i) from this univ
  intro S
  induction S using Finset.induction_on with
  | empty => rw [sum_empty];exact zero
  | @insert i S hi ih =>
    rw [card_insert_of_notMem hi,sum_insert hi,add_mul,one_mul,add_comm (S.card*h)]
    exact (hf i).add ih

end Comb

end SimilarityDimension
