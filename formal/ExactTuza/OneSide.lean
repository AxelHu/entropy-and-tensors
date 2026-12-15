import ExactTuza.Fixed

/-! A sharp variational inequality with no size bound at all on the large sides. At a prescribed binomial row count it corrects the mean-size lower bound by the entire excess of the short-side union. -/
noncomputable section
namespace ExactTuza
open Finset ExtremeBalls
open scoped Classical

variable {ι V : Type} [DecidableEq V] {I : Finset ι} {B Q : ι → Finset V}
  {a b r n : ℕ}

lemma Sys.read_capacity (s : Sys ι V a b) (r : ℕ) :
    s.capacity (↑r-a) + (∑ i ∈ s.I, #(s.B i):ℕ) = (#s.Y:ℝ) + r* #s.I := by
  rw [capacity,add_assoc,Nat.cast_sum,← sum_add_distrib]
  congr 1
  have he (i : ι) : s.share (↑r-a) i + #(s.B i) = (r:ℝ) := by
    unfold share; ring
  simp only [he,sum_const,nsmul_eq_mul,mul_comm]

theorem energy (h : Crossed I B Q) (hw : ∀ i ∈ I, #(Q i)=b)
    (hb : 2 ≤ b) (hr : threshold b ≤ r) :
    #(I.biUnion Q) + r* #I ≤ total r b (peak r b) + ∑ i ∈ I, #(B i) := by
  let a := r + ∑ i ∈ I, #(B i)
  have ha : r ≤ a := Nat.le_add_right _ _
  have he (i) (hi : i ∈ I) : #(B i) ≤ a :=
    (single_le_sum (f:=fun j => #(B j)) (fun _ _ => Nat.zero_le _) hi).trans
      (Nat.le_add_left _ _)
  let s : Sys ι V a b := ⟨I,B,Q,h,he,hw⟩
  have hv : 3*(threshold b:ℝ) ≤ 4*(a+((r:ℝ)-a)) := by
    have hh : (threshold b:ℝ) ≤ r := by exact_mod_cast hr
    linarith [Nat.cast_nonneg (α:=ℝ) r]
  obtain ⟨u,hu⟩ := effective hb (hr.trans ha) hv
  have hc : Ceiling a b (↑r-a) (total r b (peak r b)) :=
    fun j _ _ => (knot_peak (ready hb hr) rfl j a).1
  have hp := add_le_add_left (s.cap_signed hu hc) ((∑ i ∈ s.I, #(s.B i):ℕ):ℝ)
  rw [s.read_capacity] at hp
  change #s.Y + r* #s.I ≤ total r b (peak r b) + ∑ i ∈ s.I, #(s.B i)
  exact_mod_cast hp

theorem excess (h : Crossed I B Q) (hw : ∀ i ∈ I, #(Q i)=b)
    (hb : 2 ≤ b) (hn : threshold b ≤ n) (hi : #I = (n+b).choose b) :
    #(I.biUnion Q) + n* #I ≤ n+b + ∑ i ∈ I, #(B i) := by
  have hr : n ≤ liftSize n b := Nat.le_add_right _ _
  have ht := energy h hw hb (hn.trans hr)
  rw [total,lift_peak n hb,prize,← hi,Nat.sub_mul] at ht
  have hh := Nat.mul_le_mul_right (#I) hr
  omega

#print axioms energy
#print axioms excess

end ExactTuza
