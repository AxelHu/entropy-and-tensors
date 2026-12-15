import SteinerMatching.Dec
import Mathlib.Data.Real.Sqrt
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Positivity

/-! The scalar interface between the analytic inequalities and the finite check. -/
noncomputable section
namespace SteinerMatching
set_option maxHeartbeats 600000

def factor (d : ℝ) := Real.sqrt (2*d/(d+1))
def bill (d z : ℝ) := 2*d/(d+1)*(1-z)^2
def tri (k : ℝ) := 3*(k-3)
def alpha (k : ℝ) := tri k/k
def floorD (k d z : ℝ) := 3/k*((k-6)*(factor d*(1-z))+3*(bill d z/(1-alpha k*z)))
def radius (k b : ℝ) := 9/(1-(k-3)^2/(b-9/(1-(k-3)^2/b)))
def den (d z a : ℝ) := bill d z - 1 + a*z
def budget (k d l h b : ℝ) := (k*(k-2)-2*l*(k-6)*radius k b + h^2*b^2/4)/den d l 6
def fee (k h s : ℝ) := min (tri k*h) (3*s/7)

structure Case (k d z W C : ℝ) : Prop where
  six : 6 ≤ k
  dim : 3 ≤ d
  nonneg : 0 ≤ z
  zle : z ≤ 5/18
  spread : k^2 ≤ W
  first : W*den d z (9/2) ≤ k*(k-2)
  next : ∀ b, W ≤ b → W*den d z 6 ≤ k*(k-2)-2*z*(k-6)*radius k b+z^2*b^2/4
  avg : bill d z/(1-alpha k*z) ≤ 2*(1-1/k)-2*alpha k*z
  centroid : 4*floorD k d z + min 0 (5/3-16/k)*tri k*z ≤ C
  ratios : ∀ h s, z ≤ h → 0 < s → tri k ≤ s^2 →
    8*floorD k d z-4*z*(W-k^2)-12*fee k h s+14*fee k h s^2/s ≤ C
  payment : C ≤ (8-4*z)*bill d z

lemma factor_sq {d : ℝ} (hd : 0 ≤ d) : factor d ^ 2 = 2*d/(d+1) :=
  Real.sq_sqrt (by positivity)

lemma factor_pos {d : ℝ} (hd : 0 < d) : 0 < factor d := Real.sqrt_pos.2 (by positivity)

lemma alpha_bounds {k : ℝ} (hk : 6 ≤ k) : 0 ≤ alpha k ∧ alpha k < 3 := by
  have hp : 0 < k := by linarith
  unfold alpha tri
  exact ⟨div_nonneg (by linarith) hp.le, (div_lt_iff₀ hp).2 (by linarith)⟩

lemma bill_mono {d l z : ℝ} (hd : 0 ≤ d) (hl : l ≤ z) (hz : z ≤ 1) :
    bill d z ≤ bill d l := by
  unfold bill
  have h : 0 ≤ 1-z := by linarith
  gcongr

lemma den_bounds {d l z a : ℝ} (hd : 3 ≤ d) (ha : 4 ≤ a)
    (hl : 0 ≤ l) (hz : l ≤ z) : 0 < den d l a ∧ den d l a ≤ den d z a := by
  have hd' : 0 < d+1 := by linarith
  have hu : 1 < 2*d/(d+1) := (lt_div_iff₀ hd').2 (by linarith)
  have hv : 2*d/(d+1) < 2 := (div_lt_iff₀ hd').2 (by linarith)
  have mono : ∀ x y : ℝ, 0 ≤ x → x ≤ y → den d x a ≤ den d y a := by
    intro x y hx h
    have e : 0 ≤ 2*d/(d+1)*(x+y)+(a-2*(2*d/(d+1))) :=
      add_nonneg (mul_nonneg (by linarith) (by linarith)) (by linarith)
    unfold den bill
    linarith only [mul_nonneg (sub_nonneg.mpr h) e]
  refine ⟨lt_of_lt_of_le ?_ (mono 0 l le_rfl hl), mono _ _ hl hz⟩
  simp only [den, bill, sub_zero, one_pow, mul_one, mul_zero, add_zero]
  linarith

lemma radius_pos {k b : ℝ} (hk : 6 ≤ k) (hb : k^2 ≤ b) : 0 < radius k b := by
  have hbk : 36 ≤ b := by nlinarith
  have hlo : 0 < b := by linarith
  have h₁ : (k-3)^2 < b := by nlinarith
  have h₂ := sub_pos.mpr ((div_lt_one hlo).2 h₁)
  have h₃ : 9/(1-(k-3)^2/b) ≤ 3*k :=
    (div_le_iff₀ h₂).2 (by
      rw [mul_sub, ← mul_div_assoc, le_sub_iff_add_le, add_comm, ← le_sub_iff_add_le]
      apply (div_le_iff₀ hlo).2
      nlinarith only [mul_le_mul_of_nonneg_right hb (show 0 ≤ 3*k-9 by linarith),
        show 0 ≤ k*(k-3) by apply mul_nonneg <;> linarith])
  have h₄ : (k-3)^2 < b-9/(1-(k-3)^2/b) := by nlinarith
  exact div_pos (by norm_num) (sub_pos.mpr ((div_lt_one
    ((sq_nonneg _).trans_lt h₄)).2 h₄))

end SteinerMatching
