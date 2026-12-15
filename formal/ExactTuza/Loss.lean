import ExactTuza.Union

/-! Summing exposure probabilities controls all defective coordinates by the slack in the set-pair inequality. -/
noncomputable section
namespace ExactTuza
open Finset ExtremeBalls
open scoped Classical

namespace Sys
variable {ι V : Type} [DecidableEq V] {a b m L : ℕ} {s : Sys ι V a b}
  {i j : ι} {x y : V} {R T : Finset V}

lemma event_lower (hi : i ∈ s.I) (hx : x ∈ s.holes i) {p : ℝ}
    (hp : p ∈ Set.Icc (0:ℝ) 1) (hr : (b+1:ℝ)*(cone a b*p) ≤ 1/2) :
    p^(b+1) ≤ 2*avg p s.space (fun R => bit (s.exposed i x R)) := by
  have hx' := (mem_filter.mp hx).1
  have ht : #(insert x (s.Q i))=b+1 := by
    rw [card_insert_of_notMem (miss hi hx'),s.width _ hi]
  have hh : (cone a b:ℝ)*p ≤ 1 := by
    have hp' := hp.1
    nlinarith [show 0 ≤ (b:ℝ)*(cone a b*p) by positivity]
  have h := (event_average hi hx' p hp).trans (add_le_add
    (add_le_add le_rfl (internal_rate hi hx' hp.1)) (s.rival_rate ht hp.1 hh))
  linarith [mul_le_mul_of_nonneg_right hr (pow_nonneg hp.1 (b+1))]

lemma exposure_sum (s : Sys ι V a b) {p : ℝ}
    (hp : p ∈ Set.Icc (0:ℝ) 1) (hr : (b+1:ℝ)*(cone a b*p) ≤ 1/2) :
    (s.D:ℝ)*p^(b+1) ≤ 2*(b:ℝ)*(b+1)*(1-s.W) := by
  have h : (s.D:ℝ)*p^(b+1) ≤ 2*avg p s.space s.marks := by
    unfold D marks
    rw [avg_sum s.I (fun i R => ∑ x ∈ s.holes i, bit (s.exposed i x R)),
      Nat.cast_sum,sum_mul,mul_sum]
    refine sum_le_sum fun i hi => ?_
    rw [avg_sum _ (fun x R => bit (s.exposed i x R)),← nsmul_eq_mul,← sum_const,mul_sum]
    exact sum_le_sum fun x hx => event_lower hi hx hp hr
  exact h.trans ((mul_le_mul_of_nonneg_left (s.paid hp) (by norm_num : (0:ℝ) ≤ 2)).trans_eq
    (by ring))

def lossFactor (b L : ℕ) := 2*b*(b+1)*(8*L*(b+1)^3)^(b+1)

theorem defects (s : Sys ι V a b) (hb : 0 < b) (h : a+b ≤ L*m) :
    (s.D:ℝ) ≤ (lossFactor b L:ℝ)*m^(b+1)*(1-s.W) := by
  let r := 8*L*(b+1)^3*m
  have hl : 0 < L := Nat.pos_of_mul_pos_right (by omega : 0 < L*m)
  have hm : 0 < m := Nat.pos_of_mul_pos_left (by omega : 0 < L*m)
  have hr : 0 < (r:ℝ) := by unfold r; positivity
  have hu : 1 ≤ (r:ℝ) := by exact_mod_cast (show 0<r by unfold r; positivity)
  have hp : 1/(r:ℝ) ∈ Set.Icc (0:ℝ) 1 :=
    ⟨by positivity,(div_le_iff₀ hr).mpr (by linarith)⟩
  have hs : (b+1:ℝ)*(cone a b*(1/(r:ℝ))) ≤ 1/2 := by
    have hk : 2*(b+1)*cone a b ≤ r := by
      unfold cone r
      calc
        _ ≤ 2*(b+1)*(L*m*(b+1)^2) := by gcongr
        _ = 2*L*(b+1)^3*m := by ring
        _ ≤ _ := by gcongr; norm_num
    have he : (2:ℝ)*(b+1)*cone a b ≤ r := by exact_mod_cast hk
    field_simp
    nlinarith
  have hd := s.exposure_sum hp hs
  rw [div_pow,one_pow,← mul_div_assoc,mul_one,div_le_iff₀ (pow_pos hr _)] at hd
  refine hd.trans_eq ?_
  unfold lossFactor r
  push_cast
  rw [mul_pow _ (m:ℝ) (b+1)]
  ring

#print axioms defects

end Sys

end ExactTuza
