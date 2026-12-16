import TriangleClouds.Difference

noncomputable section
namespace TriangleClouds
open Finset Metric Filter Topology
open scoped Classical NNReal ENNReal

lemma odd_norm {i j : Bool} (h : i ≠ j) (a b c : ℤ) :
    1 ≤ |((N₃ (2*c + (ibit i-ibit j)) a b):ℝ)| := by
  have e : N₃ (2*c + (ibit i-ibit j)) a b ≠ 0 := by
    intro eq
    have eq' := congrArg (Int.cast (R := ZMod 2)) eq
    unfold N₃ at eq'
    push_cast at eq'
    have z : (2 : ZMod 2) = 0 := by decide
    rw [z] at eq'
    cases i <;> cases j <;> simp_all [ibit]
  exact_mod_cast (show (1 : ℤ) ≤ |N₃ (2*c + (ibit i-ibit j)) a b| from
    Int.add_one_le_of_lt (abs_pos.mpr e))

variable {p : ℝ} (hp : Root p)
include hp

lemma bound_sq (n : ℕ) :
    bound p n ^ 2 ≤ cost p ^ 2 * (rad p ^ 2) ^ n := by
  unfold bound
  rw [mul_pow,← pow_mul, mul_comm (2:ℕ),pow_mul]
  exact mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (sub_nonneg.mpr (one_le_pow₀ hp.rad_gt.le))
      (sub_le_self _ zero_le_one) 2) (sq_nonneg _)

lemma value_lower {u v : List Bool} (h : u.length = v.length) (hne : u ≠ v) :
    1 ≤ |value p u - value p v| * (cost p ^ 2 * (rad p ^ 2) ^ u.length) := by
  induction u generalizing v with
  | nil => exact (hne (List.length_eq_zero_iff.mp h.symm).symm).elim
  | cons i u ih =>
    cases v with
    | nil => simp at h
    | cons j v =>
      have h' : u.length = v.length := by simpa using h
      by_cases hij : i=j
      · subst j
        have h₁ := ih h' (by exact fun e => hne (by rw [e]))
        rw [value,value,add_sub_add_right_eq_sub,← mul_sub,abs_mul,abs_of_pos hp.pos,
          List.length_cons,pow_succ]
        calc
          _ ≤ _ := h₁
          _ ≤ 2 * (|value p u - value p v| * (cost p ^ 2 * (rad p ^ 2) ^ u.length)) :=
            le_mul_of_one_le_left (by positivity) (by norm_num)
          _ = _ := by rw [← hp.rad_mul]; ring
      · obtain ⟨a,b,c,he,hg⟩ := representation hp h'
        obtain ⟨he',hg'⟩ := expand hp he hg i j
        let A := 2*c+(ibit i-ibit j)
        let B := a+2*c
        have hq : 0 ≤ Q p A B b := by
          linarith [conj_form hp A B b,sq_nonneg (2*A-p*B+(4-p^2)*b)]
        have hv := odd_norm hij B b c
        rw [← norm_formula hp,abs_mul,abs_of_nonneg hq,← he'] at hv
        exact hv.trans (mul_le_mul_of_nonneg_left (hg'.trans (bound_sq hp _)) (abs_nonneg _))

end TriangleClouds
