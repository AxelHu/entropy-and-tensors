import DiagonalDimension.Oscillation
import DiagonalDimension.Kernel
import DiagonalDimension.FrequencyPrice

/-! Product Fourier decay, uniform in the mesh, without an asymptotic normal approximation. -/
noncomputable section
namespace DiagonalDimension
open Finset
open scoped Classical
open PadicOverlap PadicOverlap.Law
open DiagonalOverlap

variable {A I : Type*} [Fintype A] {m n : ℕ}

namespace DIFS
variable (D : DIFS A I)

variable [Fintype I]

variable (B : Finset (List A)) {Γ : Type*} [Fintype Γ] (ν : Law Γ) (Z : Γ → I → ℝ)

def Mild (s : I → ℝ) := ∀ q : I → ℕ, (∀ i, 0 < q i) →
  ∀ d : I → ℝ, (∀ i, |d i| ≤ q i) → ∀ w : B,
  ‖osc ν (D.projects B Z q s d w)‖ ≤
    Real.exp (-(1/8)*spread ν (D.projects B Z q s d w))

omit [Fintype Γ] in
lemma projects_sum {J : Type*} [Fintype J] (Y : J → Γ → I → ℝ)
    (q : I → ℕ) (s d : I → ℝ) (w : B) :
    D.projects B (tally Y univ) q s d w = tally (fun j => D.projects B (Y j) q s d w) univ := by
  funext x
  have he : D.copy B (tally Y univ) w x / s = ∑ j, D.copy B (Y j) w (x j) / s := by
    funext i
    simp only [Pi.div_apply,D.copy_val,tally,sum_apply,mul_sum,div_eq_mul_inv,sum_mul,Pi.mul_apply,Pi.inv_apply]
  unfold projects
  rw [he,test_sum]
  rfl

variable {J : Type*} [Fintype J] [DecidableEq J] (ρ : J → Law Γ) (Y : J → Γ → I → ℝ)

theorem mild_sum (s : I → ℝ) (h : ∀ j x y, 0 < (ρ j).p x → 0 < (ρ j).p y →
    ∀ (w : B) i, |D.invR w.1 i * (Y j x i - Y j y i) / s i| ≤ 1) :
    D.Mild B (joint ρ) (tally Y univ) s := by
  intro q hq d hd w
  rw [projects_sum]
  refine osc_sample ρ _ ?_
  intro j x y hx hy
  unfold projects
  rw [test_sub]
  refine test_small q hq hd fun i => ?_
  simp only [Pi.sub_apply,Pi.div_apply,D.copy_val,←sub_div,←mul_sub]
  exact h j x y hx hy w i

omit [Fintype Γ] in
lemma combine_test (q : I → ℕ) (s d : I → ℝ) :
    (fun x => test q d (atScale s (D.combine B Z) x)) =
      tally (D.projects B Z q s d) univ := by
  funext x
  have he : atScale s (D.combine B Z) x = ∑ w : B, D.copy B Z w (x w) / s := by
    funext i
    simp only [atScale,combine,tally,Pi.div_apply,sum_apply,div_eq_mul_inv,sum_mul,Pi.mul_apply,Pi.inv_apply]
  rw [he,test_sum]
  rfl

theorem decay (s : I → ℝ) (hs : ∀ i, s i ≠ 0) {c : ℝ} (hc : 0 < c) (hf : D.Spans B c)
    (hm : D.Mild B ν Z s) :
    Decay (dims ν Z s) (iid B ν) (atScale s (D.combine B Z)) (exponent I c) := by
  intro m n
  let q := dims ν Z s
  let d := delta q m n
  rw [combine_test]
  have h := osc_tensor (fun _ : B => ν) (D.projects B Z q s d) (1/8)
    (hm q (dims_pos _ _ _) d (delta_bound q m n))
  rw [spread_tally] at h
  refine h.trans (Real.exp_le_exp.mpr ?_)
  rw [neg_mul,neg_mul,neg_le_neg_iff]
  exact D.price_delta B ν Z s hs hc hf m n

end DIFS

end DiagonalDimension
