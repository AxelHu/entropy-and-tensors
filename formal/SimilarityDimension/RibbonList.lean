import SimilarityDimension.Curtain

/-! An arc almost never shifts the magnified word into a specified high-probability list. -/

noncomputable section
namespace SimilarityDimension
open Finset
open scoped Classical
open PadicOverlap PadicOverlap.Law DiagonalOverlap DiagonalDimension

variable {A E : Type*} [Fintype A] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {m n : ℕ}

namespace SIFS
variable (D : SIFS A E)

open Real Metric Topology Filter
variable {a b s t h R C α β : ℝ} {X Y : W A m → E}

open Module
variable [FiniteDimensional ℝ E]

variable {D} {H : Subgroup (Spin E)} {z : E} {v : Lead A m} {M η P : ℝ}

variable {q : Law (Lead A m)} {G : W A m → Prop} {qv : Lead A m → W A m → Prop}
    [Nonempty (Fin n)]

omit [FiniteDimensional ℝ E] in
lemma curtain_mean (D : SIFS A E) (q : Law (Lead A m))
    (P : Lead A m → W A m → Fin n → Prop) :
    (mean (uniform (Fin n)) fun i => pct (indep q (D.law m)) (fun w => P w.1 w.2 i)) =
    pct (D.curtain q n) (fun w => P w.1 w.2.1 w.2.2) := by
  rw [curtain,pct_prod]
  simp_rw [pct_prod_avg (D.law m) (uniform (Fin n))]
  rw [mean_mul q (uniform (Fin n)) (fun x i => pct (D.law m) (fun y => P x y i))]
  simp_rw [pct_prod q (D.law m)]

omit [FiniteDimensional ℝ E] in
lemma curtain_skip (hq : ∀ v, 0 < q.p v → pct (D.law m) (fun w => ¬ qv v w) ≤ η) :
    pct (D.curtain q n) (fun w => ¬ qv w.1 w.2.1) ≤ η := by
  rw [curtain,pct_prod]
  refine le_trans (mean_le _ fun i hi => ?_) (mean_const _ _).le
  rw [pct_prod_avg]
  exact le_trans (mean_mono _ fun _ => hq i hi) (mean_const _ _).le

lemma Outer.ribbon (hx : D.Outer X s) (hq : D.Second q s)
    (hs : 0 < s) (h₁ : s ≤ 1) (hC : 0 ≤ C) (hR : 0 ≤ R) (hM : 0 ≤ M) (hP : 0 ≤ P)
    (U : Spin E) (hz : ‖z‖ ≤ R)
    (arc : ShortArc H z R (2*(C+finrank ℝ E+R)) s n)
    (hg : Narrow (D.law m) D.B G (D.aperture (C+finrank ℝ E) R*s) P)
    (ht : ∀ V ∈ lines E, ∃ T : W A m → Prop,
      pct (D.law m) (fun w => ¬ T w) ≤ η ∧
      Narrow (D.law m) (D.shadowB V) T (D.slit (C+finrank ℝ E) R*s) M)
    (Y : W A m → E) (B : ℝ) :
    (mean (uniform (Fin n)) fun i => pct (indep q (D.law m)) (fun w =>
      D.booked G w.1 ∧ reaches (D.law m) Y s B C (X (D.joins w.1 w.2)+U (arc.g i z)))) ≤
    η+crowd E (C+(4*D.radius+R))*(exp B*(M*(n:ℝ)⁻¹*(2*P))) := by
  have he : U arc.v ≠ 0 := by simpa using arc.live
  choose! T hT hT' using fun v hv => hx.sliver (hq.2 v hv) hs he ht
  have hN := hx.combine_bound hq hs h₁ (add_nonneg hC (Nat.cast_nonneg _)) hR hM
    U arc hg hT'
  letI := D.letters
  let y : W A m := Classical.choice inferInstance
  have hb : ∀ w, D.cut G T w → ‖D.sweep X (fun i => U (arc.g i z)) w - X y‖ ≤ 4*D.radius+R := by
    intro w _
    rw [sweep,add_sub_right_comm]
    exact (norm_add_le _ _).trans (add_le_add (Scene.bound hx hs.le h₁ _ _)
      (by rw [U.norm_map,LinearIsometryEquiv.norm_map];exact hz))
  have hh := list_ball (D.law m) Y B (by positivity) hC hs h₁ (X y) (by positivity) hb hN
  rw [curtain_mean D q (fun i w j => D.booked G i ∧
    reaches (D.law m) Y s B C (X (D.joins i w)+U (arc.g j z)))]
  refine (pct_two _ _ _ _ ?_).trans (add_le_add (curtain_skip (n:=n) hT) hh)
  rintro w ⟨hw,he'⟩
  by_cases ht' : T w.1 w.2.1
  · exact Or.inr ⟨⟨hw,ht'⟩,he'⟩
  exact Or.inl ht'

end SIFS

end SimilarityDimension
