import DiagonalDimension.PacketAction

/-! Pointwise control of the perturbation, including a fixed variance floor on the heavy histories. -/
noncomputable section
namespace DiagonalDimension
open Finset
open scoped Classical
open PadicOverlap PadicOverlap.Law
open DiagonalOverlap

universe u v w
variable {A : Type u} {I : Type w} {J : Type v} [Fintype A] [Fintype I] [Fintype J] [DecidableEq J] {t : ℕ}

namespace DIFS
variable (D : DIFS A I) (S : Finset I) (ε : ℝ) (B : Bundle t J)

omit [DecidableEq J] in
lemma active_cap (x : W A t) :
    ∑ i ∈ D.active S ε B x, D.weight S ε B x i ≤ 2 := by
  unfold active packet
  split
  · rename_i h
    exact (Classical.choose_spec h).2.2
  · simp

lemma noise_upper (hε : 0 < ε) (x : W A t) (i : I) :
    axisV (D.noiseLaw S ε B x) (D.noise S ε B x) i ≤ 2 := by
  refine le_trans (single_le_sum (s:=univ) (f:=axisV (D.noiseLaw S ε B x) (D.noise S ε B x))
    (fun j _ => axisV_nn _ _ j) (mem_univ i)) ?_
  rw [D.noise_trace S ε B hε]
  exact D.active_cap S ε B x

lemma noise_lower (hε : 0 < ε) (hc : ε^2 * (Fintype.card I:ℝ) ≤ 1)
    (x : W A t) (hx : x ∈ D.heavy S ε B) :
    ∃ i ∈ S, 1 / ((Fintype.card I:ℝ) + 1) ≤
      axisV (D.noiseLaw S ε B x) (D.noise S ε B x) i := by
  have h := (packet_ok _ _ (fun i _ => D.weight_small S ε B hc x i) (mem_filter.mp hx).2).2.1
  change 1 ≤ ∑ i ∈ D.active S ε B x, D.weight S ε B x i at h
  rw [←D.noise_trace S ε B hε x] at h
  by_contra! h'
  have hu (i : I) : axisV (D.noiseLaw S ε B x) (D.noise S ε B x) i ≤
      1 / ((Fintype.card I:ℝ) + 1) := by
    by_cases hi : i ∈ S
    · exact (h' i hi).le
    · simp only [axisV,spread,D.noise_zero S ε B x _ hi,sub_zero,zero_pow (by decide : 2 ≠ 0),
        mean_const]
      positivity
  have he := h.trans (sum_le_sum (fun i _ => hu i))
  simp only [sum_const,card_univ,nsmul_eq_mul,←mul_div_assoc,mul_one] at he
  rw [le_div_iff₀ (by positivity)] at he
  linarith

lemma tick (hε : 0 < ε) (hc : ε^2 * (Fintype.card I:ℝ) ≤ 1)
    (x : W A t) (hx : x ∈ D.heavy S ε B) {k n : ℕ} {δ : ℝ}
    (hg : Grows.{u,v,u,w} D S k n δ ε (1 / ((Fintype.card I:ℝ) + 1))) :
    D.F S n + δ*n ≤ D.N S (D.noiseLaw S ε B x) (D.noise S ε B x) (n+k) :=
  hg (Γ:=W A t) (J:=J) (D.draw S ε B x) (D.pieces S ε B x) (D.pieces_tiny S ε B hε x) (D.noise_lower S ε B hε hc x hx)

end DIFS

end DiagonalDimension
