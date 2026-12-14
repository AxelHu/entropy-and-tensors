import CommutingGraph.Bipartite

/-! The two limiting factors are intrinsic to the joint profile. -/
noncomputable section
namespace CommutingGraph
open Subgroup Finset Filter
open scoped Classical BigOperators commutatorElement Topology

lemma power_compare {x y c : ℕ} (hy : 0 < y) (hc : 0 < c)
    (h : ∀ r : ℕ, 0 < r → x^r ≤ c*y^r) : x ≤ y := by
  by_contra! hn
  have hy' : 0 < (y:ℝ) := by positivity
  have hu : 1 < (x:ℝ) / y := (one_lt_div hy').mpr (Nat.cast_lt.mpr hn)
  obtain ⟨r,hr⟩ := pow_unbounded_of_one_lt (c:ℝ) hu
  have hr' : 0 < r := by
    by_contra! hz
    rw [show r = 0 by omega,pow_zero] at hr
    exact (Nat.one_le_cast.mpr hc).not_gt hr
  rw [div_pow,lt_div_iff₀ (by positivity)] at hr
  have hl : (x:ℝ)^r ≤ c * (y:ℝ)^r := by exact_mod_cast h r hr'
  exact hr.not_ge hl

variable {A B : FG} {m n a b : ℕ}

lemma rect_compare (hm : 0 < m) (hn : 0 < n) (ha : 0 < a) (hb : 0 < b)
    (h : A.law m n ≤ B.law a b) (r s : ℕ) [NeZero r] [NeZero s] :
    a^(r+s) * b^(r*s) ≤ Fintype.card A.G^r * (m^(r+s)*n^(r*s)) := by
  let T := rectTest r s
  have he := (div_le_div_of_nonneg_right (rect_low r s A)
    (show 0 ≤ (m:ℝ)^T.v * (n:ℝ)^T.e by positivity)).trans ((h T).trans
      (div_le_div_of_nonneg_right (B.bounded T) (by positivity)))
  unfold T at he
  rw [rect_v,rect_e,div_div,one_div_le_one_div (by positivity) (by positivity)] at he
  exact_mod_cast he

theorem scale_compare (hm : 0 < m) (hn : 0 < n) (ha : 0 < a) (hb : 0 < b)
    (h : A.law m n ≤ B.law a b) : b ≤ n ∧ a*b ≤ m*n := by
  have hc : 0 < Fintype.card A.G := Fintype.card_pos
  constructor
  · apply power_compare hn (show 0 < Fintype.card A.G * (m*m) by positivity)
    intro r hr
    letI : NeZero r := ⟨hr.ne'⟩
    have he := (Nat.le_mul_of_pos_left _ (Nat.pow_pos ha)).trans
      (rect_compare hm hn ha hb h r r)
    apply (Nat.pow_le_pow_iff_left hr.ne').mp
    simpa only [pow_add,pow_mul,mul_pow,mul_assoc] using he
  apply power_compare (Nat.mul_pos hm hn) (show 0 < Fintype.card A.G * m by positivity)
  intro r hr
  letI : NeZero r := ⟨hr.ne'⟩
  have he := rect_compare hm hn ha hb h 1 r
  rw [pow_add,pow_add,pow_one,pow_one,pow_one,one_mul,←mul_assoc,mul_assoc a] at he
  rw [mul_pow,mul_pow]
  exact (Nat.le_mul_of_pos_left _ ha).trans (he.trans_eq (by ring))

theorem unique_scales (hm : 0 < m) (hn : 0 < n) (ha : 0 < a) (hb : 0 < b)
    (h : A.law m n = B.law a b) : m = a ∧ n = b := by
  obtain ⟨h₁,h₂⟩ := scale_compare hm hn ha hb h.le
  obtain ⟨h₃,h₄⟩ := scale_compare ha hb hm hn h.ge
  have he := h₃.antisymm h₁
  subst b
  exact ⟨Nat.eq_of_mul_eq_mul_right hn (h₄.antisymm h₂),rfl⟩

end CommutingGraph
