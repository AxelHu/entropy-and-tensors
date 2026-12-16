import SparseMarkers.Digits

/-! A cubically flat rational function without real poles. -/
open Finset
namespace SparseMarkers
set_option maxHeartbeats 1200000

noncomputable section

abbrev E := ℝ × ℝ
def φ (t : ℝ) : ℝ := t^3/(1+t^2)
def Q (z : E) : ℝ := φ (z.1-ξ 0) + z.2

lemma φ_odd (x : ℝ) : φ (-x) = -φ x := by
  unfold φ; ring_nf

lemma φ_nonneg {x : ℝ} (hx : 0 ≤ x) : 0 ≤ φ x := by unfold φ; positivity

lemma φ_bounds (x : ℝ) (hx : |x| ≤ 1) :
    |x|^3/2 ≤ |φ x| ∧ |φ x| ≤ |x|^3 := by
  unfold φ
  rw [abs_div,abs_pow,abs_of_pos (by positivity : 0 < 1+x^2)]
  have hn := sq_le_sq.mpr (hx.trans (le_abs_self _))
  constructor
  · rw [le_div_iff₀ (by positivity)]
    nlinarith [mul_nonneg (pow_nonneg (abs_nonneg x) 3)
      (show 0 ≤ 1-x^2 by linarith)]
  · rw [div_le_iff₀ (by positivity)]
    nlinarith [mul_nonneg (pow_nonneg (abs_nonneg x) 3) (sq_nonneg x)]

lemma φ_low {x y : ℝ} (hy : 0 ≤ y) (hx : x ≤ 1) (h : y ≤ x) :
    y^3/2 ≤ φ x := by
  have hp := hy.trans h
  have g := (φ_bounds x (by rwa [abs_of_nonneg hp])).1
  rw [abs_of_nonneg hp,abs_of_nonneg (φ_nonneg hp)] at g
  linarith [pow_le_pow_left₀ hy h 3]

lemma φ_neg {x y : ℝ} (hy : 0 ≤ y) (hx : -1 ≤ x) (h : x ≤ -y) :
    φ x ≤ -(y^3/2) := by
  have g := φ_low hy (x:=-x) (by linarith) (by linarith)
  rw [φ_odd] at g
  linarith

lemma φ_lip (x y : ℝ) : |φ x - φ y| ≤ 2*|x-y| := by
  have h : φ x - φ y = (x-y) - (x-y)*(1-x*y) / ((1+x^2)*(1+y^2)) := by
    rw [show φ x = x - x/(1+x^2) by unfold φ; rw [sub_div' (by positivity : 1+x^2 ≠ 0)];ring,
        show φ y = y - y/(1+y^2) by unfold φ; rw [sub_div' (by positivity : 1+y^2 ≠ 0)];ring]
    rw [show x - x/(1+x^2) - (y-y/(1+y^2)) = x-y-(x/(1+x^2)-y/(1+y^2)) by ring,
      div_sub_div _ _ (by positivity) (by positivity)]
    ring
  rw [h,two_mul]
  refine (abs_sub _ _).trans (add_le_add (le_refl _) ?_)
  rw [abs_div,abs_mul,abs_of_pos (by positivity : 0 < (1+x^2)*(1+y^2))]
  refine (div_le_iff₀ (by positivity)).mpr ?_
  apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
  rw [abs_le]
  constructor <;> nlinarith [sq_nonneg (x*y),sq_nonneg (x+y),sq_nonneg (x-y),
    sq_nonneg x,sq_nonneg y]

def A (i : ℝ) (z : E) : E := (r*z.1+(1-r)*i,r^6*z.2)
def B (c : ℝ) (z : E) : E := (c-γ*Q z,d+γ*(z.1-ξ 0))
def G := B r
def H := B (1/2)

def cube : Set E := {z | (0 ≤ z.1 ∧ z.1 ≤ 1) ∧ (0 ≤ z.2 ∧ z.2 ≤ 2*r)}
lemma origin_mem : (0:E) ∈ cube := by norm_num [cube,r]
lemma cube_compact : IsCompact cube :=
  (isCompact_Icc (a:=(0:ℝ)) (b:=1)).prod (isCompact_Icc (a:=(0:ℝ)) (b:=2*r))

lemma xdist {z : E} (hz : z ∈ cube) (l : ℕ) : |z.1-ξ l| ≤ 1 := by
  rw [abs_le];constructor <;> linarith [hz.1,xib l]

lemma Qbound {z : E} (hz : z ∈ cube) : |Q z| ≤ 2 := by
  have hp := (φ_bounds _ (xdist hz 0)).2
  have ht := pow_le_one₀ (abs_nonneg _) (xdist hz 0) (n:=3)
  unfold Q
  refine (abs_add_le _ _).trans ?_
  rw [abs_of_nonneg hz.2.1]
  have he := hz.2.2
  dsimp [r] at he
  linarith

lemma Bx (c : ℝ) {z : E} (hz : z ∈ cube) :
    c - 2*γ ≤ (B c z).1 ∧ (B c z).1 ≤ c+2*γ := by
  have hn := abs_le.mp (Qbound hz)
  dsimp [B]
  constructor <;> nlinarith [γp]

lemma By (c : ℝ) {z : E} (hz : z ∈ cube) :
    r/2 ≤ (B c z).2 ∧ (B c z).2 ≤ 2*r := by
  have hn := abs_le.mp (xdist hz 0)
  dsimp [B,d,γ,r]
  constructor <;> linarith

lemma Bmaps {c : ℝ} (hc : r ≤ c) (hc' : c ≤ 1/2) : Set.MapsTo (B c) cube cube := by
  intro z hz
  have e := Bx c hz
  have g := By c hz
  exact ⟨⟨by dsimp [γ,r] at e hc; linarith,by dsimp [γ,r] at e; linarith⟩,
    ⟨by linarith [rp],g.2⟩⟩

lemma Amaps {i : ℝ} (hi : 0 ≤ i) (hi' : i ≤ 1) : Set.MapsTo (A i) cube cube := by
  rintro z ⟨⟨h1,h2⟩,⟨h3,h4⟩⟩
  dsimp [A,cube,r]
  dsimp [r] at h4
  exact ⟨⟨by linarith,by linarith⟩,⟨by linarith,by linarith⟩⟩
end

end SparseMarkers
