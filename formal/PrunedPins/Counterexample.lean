import PrunedPins.Plane

/-! The planar set has dimension at least three halves and every pinned distance set has dimension below one. -/
open Finset
namespace PrunedPins
set_option maxHeartbeats 1200000

open Metric
noncomputable section

theorem count_packet (k : ℕ) (S : Finset Plane)
    (h : Cover (F ∩ closedBall 0 (2/(Q (8^k))^2)) (1/(3*(Q (8^k))^3)) S) :
    2^(15*(8^k)) ≤ S.card := by
  classical
  let n := 8^k
  have h' (u : Pair) (hu : u ∈ packet n) : ∃ z ∈ S, dist (pt n u) z ≤ 1/(3*(Q n)^3) :=
    h (pt n u) ⟨in_F k hu,mem_closedBall.mpr (pt_small ((chosen n).1 hu))⟩
  choose! f e d using h'
  refine (chosen n).2.1.trans (card_le_card_of_injOn f (fun u hu => e u hu) ?_)
  intro u hu v hv q
  by_contra t
  have low := pt_sep n t
  have up := dist_triangle_right (pt n u) (pt n v) (f u)
  have t' := d u hu
  rw [q] at up t'
  have hp := qp n
  have g : 1/(3*(Q n)^3) + 1/(3*(Q n)^3) < 1/(Q n)^3 := by
    field_simp;norm_num
  linarith [d v hv]

theorem growth {s : ℝ} (g : Upper F s) :
    ∃ C : ℝ, ∀ k : ℕ,
      ((2:ℝ)^15 / ((B:ℝ)^s))^(8^k) ≤ C := by
  obtain ⟨_,C,_,h⟩ := g
  refine ⟨C*6^s,?_⟩
  intro k
  let n := 8^k
  have hp := qp n
  have hq : 2 ≤ Q n := by
    have l : (1:ℕ) ≤ n := Nat.one_le_iff_ne_zero.mpr (by unfold n;positivity)
    refine le_trans ?_ (qmono l)
    rw [Q,pow_one];norm_num [B]
  have sub : 1/(3*(Q n)^3) ≤ 2/(Q n)^2 := by field_simp;linarith
  obtain ⟨S,hS,d⟩ := h 0 zero_mem _ _ (by positivity) sub
    (by rw [div_le_iff₀ (by positivity)];nlinarith)
  have u : (2:ℝ)^(15*n) ≤ S.card := by exact_mod_cast count_packet k S hS
  have e : 2/(Q n)^2 / (1/(3*(Q n)^3)) = 6*Q n := by field_simp;norm_num
  rw [e,Real.mul_rpow (by norm_num) hp.le,← mul_assoc] at d
  have bb := b_pos
  change ((2:ℝ)^15 / ((B:ℝ)^s))^n ≤ _
  rw [div_pow,div_le_iff₀ (by positivity),← pow_mul,← Real.rpow_mul_natCast bb.le,
    mul_comm s,Real.rpow_natCast_mul bb.le]
  exact u.trans d

theorem big : 3/2 ≤ dimA F := by
  apply le_csInf (show {s | Upper F s}.Nonempty from ⟨_,plane_exponent _⟩)
  intro s hs
  by_contra! e
  obtain ⟨C,hC⟩ := growth hs
  have b := b_pos
  have bh : (B:ℝ)^((3:ℝ)/2) = (2:ℝ)^15 := by
    rw [show (B:ℝ) = (2:ℝ)^10 by norm_num [B],
      ← Real.rpow_natCast_mul (by norm_num : (0:ℝ) ≤ 2),
      show ((10:ℕ):ℝ)*(3/2) = ((15:ℕ):ℝ) by norm_num,Real.rpow_natCast]
  have h : 1 < (2:ℝ)^15 / (B:ℝ)^s := by
    rw [one_lt_div (by positivity),← bh]
    exact Real.rpow_lt_rpow_of_exponent_lt b_gt e
  obtain ⟨k,hk⟩ := pow_unbounded_of_one_lt C h
  exact not_le_of_gt hk ((pow_le_pow_right₀ h.le
    (Nat.lt_pow_self (a := 8) (n := k) (by decide)).le).trans (hC k))

theorem question_17_9_3 :
    ∃ E : Set Plane, E.Nonempty ∧ IsCompact E ∧ E.Countable ∧
      3/2 ≤ dimA E ∧ ∀ x ∈ E, dimA (dist x '' E) < 1 :=
  ⟨F,⟨_,zero_mem⟩,compact,countable,big,fun _ hx => pinned hx⟩
end

end PrunedPins
