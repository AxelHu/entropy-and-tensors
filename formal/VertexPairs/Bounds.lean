import VertexPairs.Distances

/-! Rational affine cost envelopes; both are used for arbitrary dimension. -/
noncomputable section
open Finset Module
open scoped RealInnerProductSpace
namespace VertexPairs
variable {E I : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [DecidableEq I]
  {v : I → E} {z : ℝ}
set_option maxHeartbeats 1400000

lemma t_range : 707/1000 ≤ t ∧ t ≤ 708/1000 := by
  have hn : 0 ≤ t := by unfold t; positivity
  constructor <;> nlinarith [t_sq]

def a (z : ℝ) := 45/1000*z
def b (z : ℝ) := 46/100+35/1000*z

lemma Gram.vw_bounds (h : Gram v z) (hz : 0 < z) (hz' : z ≤ 1/3)
    (k : I) {i j : I} (ne : i≠j) : dist (v k) (w v i j) ≤ 1 ∧
    1-dist (v k) (w v i j) ≤ a z + b z*(hit k i + hit k j) := by
  have he : hit k i + hit k j = 0 ∨ hit k i + hit k j = 1 := by
    by_cases hi : k=i
    · subst k; simp [hit,ne]
    by_cases hj : k=j
    · subst k; simp [hit,Ne.symm ne]
    simp [hit,hi,hj]
  have hq := h.vw k ne
  obtain ⟨lo,hi⟩ := t_range
  have hn : 0 ≤ dist (v k) (w v i j) := dist_nonneg
  have hz2 : z*z ≤ z := by nlinarith
  have ht : 0 ≤ 3/2 - 2*t := by linarith
  unfold a b
  rcases he with hx|hx <;> rw [hx] at hq ⊢
  · constructor
    · nlinarith [mul_nonneg ht hz.le]
    by_contra! h'
    have hlt : dist (v k) (w v i j) < 1-45/1000*z := by linarith
    nlinarith [mul_nonneg (sub_nonneg.mpr lo) hz.le, pow_lt_pow_left₀ hlt hn (by decide : (2:ℕ)≠0)]
  constructor
  · nlinarith [mul_nonneg ht hz.le]
  by_contra! h'
  have hlt : dist (v k) (w v i j) < 1/2+4/100*(1-2*z) := by linarith
  have hf : 0 ≤ 1-2*z := by linarith
  nlinarith [mul_nonneg (sub_nonneg.mpr hi) hf,
    mul_nonneg hf hz.le, pow_lt_pow_left₀ hlt hn (by decide : (2:ℕ)≠0)]

lemma Gram.ww_bounds (h : Gram v z) {i j k l : I} (e : i≠j) (f : k≠l) :
    dist (w v i j) (w v k l) ≤ 1 ∧
    1-dist (w v i j) (w v k l) ≤
      3/10*(hit i k+hit i l+hit j k+hit j l) +
      4/10*(hit i k*hit j l + hit i l*hit j k) := by
  have hq := h.ww e f
  have hn : 0 ≤ dist (w v i j) (w v k l) := dist_nonneg
  have hv : ∀ s u : I, 0 ≤ hit s u := by intros;unfold hit;split <;> norm_num
  constructor
  · nlinarith [hv i k,hv i l,hv j k,hv j l]
  by_cases ik : i=k
  · subst k
    by_cases jl : j=l
    · subst l; simp [hit,e,Ne.symm e];linarith
    simp only [hit,if_true,if_neg f,if_neg (Ne.symm e),if_neg jl] at hq ⊢
    nlinarith
  by_cases il : i=l
  · subst l
    by_cases jk : j=k
    · subst k; simp [hit,e,Ne.symm e];linarith
    simp only [hit,if_true,if_neg ik,if_neg (Ne.symm e),if_neg jk] at hq ⊢
    nlinarith
  by_cases jk : j=k
  · subst k
    simp only [hit,if_true,if_neg e,if_neg il,if_neg f] at hq ⊢
    nlinarith
  by_cases jl : j=l
  · subst l
    simp only [hit,if_true,if_neg ik,if_neg e,if_neg jk] at hq ⊢
    nlinarith
  simp only [hit,if_neg ik,if_neg il,if_neg jk,if_neg jl] at hq ⊢
  nlinarith

end VertexPairs
