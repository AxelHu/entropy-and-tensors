import DiagonalDimension.Freeze

/-! A large stake gives a deterministic disjoint sample, uniform in the eventual length of history. -/
noncomputable section
namespace DiagonalDimension
open Finset
open scoped Classical
open PadicOverlap PadicOverlap.Law
open DiagonalOverlap

open Filter Topology
variable {A I : Type*} [Fintype A] [Fintype I] {M : ℕ}

namespace DIFS
variable (D : DIFS A I) (S : Finset I)

/-- The constants are chosen before the mesh. The necessary length of history can depend on the mesh. -/
theorem disjoint_sampling (hr : D.Regime M) (hs : 0 < D.surplus S) :
    ∃ η : ℝ, 0 < η ∧ ∀ ε : ℝ, 0 < ε → ε^2 * (Fintype.card I:ℝ) ≤ 1 →
      ∀ᶠ t : ℕ in atTop, ∃ (J : Type) (_ : Fintype J) (B : Bundle t J),
        η ≤ (D.law t).mass (D.heavy S ε B) := by
  obtain ⟨c,C,hc,hC,hb⟩ := D.bands S hr hs
  let d := (Fintype.card I:ℝ)
  have hd : 0 ≤ d := Nat.cast_nonneg _
  refine ⟨(c/4)^2/(4*(d*C/2+2*C^2)),by positivity,fun ε hε hsmall => ?_⟩
  obtain ⟨k,hk,h⟩ := ((eventually_gt_atTop (0:ℕ)).and
    (small_fixed 1 (by positivity : 0 < ε^2*c/8))).exists
  haveI : NeZero k := ⟨hk.ne'⟩
  have hh : 1 ≤ ε^2 * (Fintype.card (Fin k) * (c/4)/2) := by
    rw [Fintype.card_fin]
    linarith only [h]
  filter_upwards [arrange (hb ε hε) k] with t ht
  obtain ⟨a,n,m,ho,hh'⟩ := ht
  haveI : ∀ i, NeZero (n i) := fun i => ⟨(hh' i).2.1.ne'⟩
  let Z (i : Fin k) (j : Candidate (m i) (n i)) (x : W A t) := D.billAt S ε (a i) j x
  let v (x : Trial m n (Fin t) A) (j : Item m n) := ε^2 * Z j.1 j.2 x.2
  have hu (i j x) : Z i j x ≤ d := D.score_le S ε _ _
  have hp := absolute_packet clock a (fun _ : Fin t => D.μ) Z v hd hc hC (sq_nonneg ε)
    (fun _ _ _ => D.score_nn S ε _ _) hu
    (fun _ _ x y he => D.charge_past S ε x y he)
    (fun i x => ((hh' i).2.2 t (hh' i).1 x).1)
    (fun i x => ((hh' i).2.2 t (hh' i).1 x).2) hh
    (fun x j _ => (mul_le_mul_of_nonneg_left (hu j.1 j.2 x.2) (sq_nonneg ε)).trans hsmall)
    (fun _ _ _ _ => le_rfl)
  obtain ⟨J,inst,B,hB⟩ := D.freeze S ε ho (fun i => (hh' i).1) v (fun _ _ => rfl)
  exact ⟨J,inst,B,hp.trans hB⟩

end DIFS

end DiagonalDimension
