import Mathlib.Topology.MetricSpace.HausdorffDistance
import Mathlib.Topology.Order.Compact
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Two rational contractions on three-space. -/
open Finset
namespace PowerCrust
set_option maxHeartbeats 1200000

noncomputable section

abbrev E := ℝ × ℝ × ℝ

def p : ℝ := 1/4

lemma pp : 0 < p := by norm_num [p]
lemma pl : p < 1 := by norm_num [p]
lemma pw (n : ℕ) : 0 < p^n := pow_pos pp n
lemma pu (n : ℕ) : p^n ≤ 1 := pow_le_one₀ pp.le pl.le
lemma pm {m n : ℕ} (h : m ≤ n) : p^n ≤ p^m :=
  pow_le_pow_of_le_one pp.le pl.le h

def φ (x : ℝ) : ℝ := x^2/(1+x^2)
def Q (x : E) : ℝ := φ x.1 + x.2.1

lemma φbounds (x : ℝ) : 0 ≤ φ x ∧ φ x ≤ 1 := by
  unfold φ
  exact ⟨by positivity,(div_le_iff₀ (by positivity)).mpr (by linarith)⟩

lemma φ_lip (x y : ℝ) : |φ x - φ y| ≤ |x-y| := by
  have h : φ x - φ y = (x-y)*(x+y) / ((1+x^2)*(1+y^2)) := by
    unfold φ
    rw [div_sub_div _ _ (by positivity) (by positivity)]
    ring
  rw [h,abs_div,abs_mul,abs_of_pos (by positivity : 0 < (1+x^2)*(1+y^2))]
  refine (div_le_iff₀ (by positivity)).mpr ?_
  apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
  rw [abs_le]
  constructor <;>
    nlinarith [sq_nonneg (x*y),sq_nonneg (x+1/2),sq_nonneg (x-1/2),
      sq_nonneg (y+1/2),sq_nonneg (y-1/2)]

def F (x : E) : E := (p^2*x.1, p^8*x.2.1, p^3*x.2.2)
def G (x : E) : E := (p^2*Q x, p - p^2*x.1, p+p^3*x.2.2)

def cube : Set E := {z | (0 ≤ z.1 ∧ z.1 ≤ 1) ∧
  (0 ≤ z.2.1 ∧ z.2.1 ≤ 1) ∧ (0 ≤ z.2.2 ∧ z.2.2 ≤ 1)}

lemma origin_mem : (0:E) ∈ cube := by norm_num [cube]

lemma cube_compact : IsCompact cube := by
  have h := isCompact_Icc (a:=(0:ℝ)) (b:=1)
  exact h.prod (h.prod h)

lemma Qbound {x : E} (hx : x ∈ cube) : 0 ≤ Q x ∧ Q x ≤ 2 := by
  unfold Q
  constructor <;> linarith [φbounds x.1,hx.2.1]

lemma F_maps : Set.MapsTo F cube cube := by
  intro x hx
  rcases hx with ⟨⟨u,v⟩,⟨a,b⟩,⟨e,g⟩⟩
  dsimp [F,cube,p]
  exact ⟨⟨by linarith,by linarith⟩,⟨by linarith,by linarith⟩,⟨by linarith,by linarith⟩⟩

lemma G_maps : Set.MapsTo G cube cube := by
  intro x hx
  have h := Qbound hx
  rcases hx with ⟨⟨u,v⟩,⟨a,b⟩,⟨e,g⟩⟩
  dsimp [G,cube,p]
  exact ⟨⟨by linarith,by linarith⟩,⟨by linarith,by linarith⟩,⟨by linarith,by linarith⟩⟩

lemma cube_gap {x y : E} (hx : x ∈ cube) (hy : y ∈ cube) :
    1/8 ≤ (G y).2.2 - (F x).2.2 := by
  dsimp [F,G,p]
  linarith [hx.2.2,hy.2.2]
end

end PowerCrust
