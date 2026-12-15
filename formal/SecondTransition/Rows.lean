import FactorialThreshold.Scalar

noncomputable section
namespace SecondTransition
open FactorialThreshold Finset
open scoped Classical

variable {w x e d p u B b β δ : ℝ} {h : ℕ}

/-- The price of a previously available direction. -/
def tax (h : ℕ) (w : ℝ) := 1 + terms w h - (h+1)*w^h

/-- Discount only the part of the price above the linear floor. -/
def price (p : ℝ) (h : ℕ) (w : ℝ) := p*tax h w+(1-p)*(1-w)

def ranked (h : ℕ) (w x e : ℝ) := x^(h+1)+(h+1)*e*w^h

def gain (p : ℝ) (h : ℕ) (w B d e : ℝ) :=
  -d*p*terms w h + e*max 0 (B-price p h w)

def rent (p : ℝ) (h : ℕ) (w B : ℝ) := (1-w)*max 0 (B-price p h w)

def tariff (p : ℝ) (h : ℕ) (w B : ℝ) := p*terms w h + max 0 (B-price p h w)

def profit (h : ℕ) (β w : ℝ) :=
  β * (((h+1)-h*w)*w^h-w) - (h+1)*w^h

lemma gain_identity (hh : d+e=1-x) :
    ranked h w x e - x - e*(1-B) =
    -d*terms w h + e*(B-tax h w) - (1-x)*(terms x h-terms w h) := by
  unfold ranked tax
  nlinarith only [terms_geom x h,congrArg (·*terms w h) hh]

lemma profit_identity (h : ℕ) (β w : ℝ) :
    profit h β w = (β*(1-w)-1)*(1-tax h w)-terms w h := by
  unfold profit tax
  have ha := terms_geom w h
  rw [pow_succ] at ha
  nlinarith only [congrArg (β*·) ha]

lemma terms_nonneg (h : ℕ) (hw : 0 ≤ w) : 0 ≤ terms w h := by
  cases h with
  | zero => simp [terms]
  | succ h => exact hw.trans (terms_first hw (Nat.succ_pos h))

lemma terms_mono (h : ℕ) (hw : 0 ≤ w) (hx : w ≤ x) : terms w h ≤ terms x h := by
  induction h with
  | zero => simp [terms]
  | succ h ih => exact add_le_add ih (pow_le_pow_left₀ hw hx _)

/-- Factor out 1-w without division, including at the endpoint. -/
def multiplier (w : ℝ) : ℕ → ℝ
  | 0 => 0
  | n+1 => multiplier w n+(n+1)*w^n

lemma tax_split (h : ℕ) (w : ℝ) :
    tax h w = (1-w)*multiplier w h := by
  induction h with
  | zero => simp [tax,terms,multiplier]
  | succ h ih =>
    rw [multiplier]
    unfold tax at *
    rw [terms,Nat.cast_succ,pow_succ]
    linarith only [ih]

lemma multiplier_mono (hw : 0 ≤ w) (hx : w ≤ x) (h : ℕ) :
    multiplier w h ≤ multiplier x h := by
  induction h with
  | zero => simp [multiplier]
  | succ h ih =>
    exact add_le_add ih (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hw hx h) (by positivity))

lemma multiplier_two (hh : 2 ≤ h) (hw : 0 ≤ w) : 1+2*w ≤ multiplier w h := by
  induction h,hh using Nat.le_induction with
  | base => simp [multiplier]; linarith
  | succ n _ ih => exact le_add_of_le_of_nonneg ih (by positivity)

lemma tax_lower (hh : 2 ≤ h) (hw : 0 ≤ w) (hw' : w ≤ 1) :
    (1-w)*(1+2*w) ≤ tax h w := by
  rw [tax_split]
  exact mul_le_mul_of_nonneg_left (multiplier_two hh hw) (sub_nonneg.mpr hw')

lemma price_one (h : ℕ) (w : ℝ) : price 1 h w = tax h w := by simp [price]

lemma price_floor (hh : 2 ≤ h) (hw : 0 ≤ w) (hw' : w ≤ 1) (hp : 0 ≤ p) :
    1-w ≤ price p h w := by
  have ht : 1-w ≤ tax h w := by nlinarith [tax_lower hh hw hw']
  unfold price
  nlinarith only [mul_le_mul_of_nonneg_left ht hp]

lemma price_small (hh : 2 ≤ h) (hw : 0 ≤ w) (hw' : w ≤ 1/4) (hp : 3/4 ≤ p) :
    1 ≤ price p h w := by
  have ht : 1-w+3*w/2 ≤ tax h w := by nlinarith [tax_lower hh hw (by linarith : w ≤ 1)]
  unfold price
  nlinarith only [mul_le_mul_of_nonneg_left ht (show 0 ≤ p by linarith),
    mul_le_mul_of_nonneg_right hp hw,hw]


end SecondTransition
end
