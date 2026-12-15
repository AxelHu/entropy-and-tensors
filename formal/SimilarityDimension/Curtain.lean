import SimilarityDimension.Swept

/-! Product estimate for a moving fine ball: ambient mass, transverse mass and reciprocal sample size. -/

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

def Second (D : SIFS A E) (q : Law (Lead A m)) (s : ℝ) : Prop :=
  maps (indep q (D.law m)) (D.law m) (fun w => D.joins w.1 w.2) ∧
  ∀ v, 0 < q.p v → D.Middle v s

def booked (D : SIFS A E) (G : W A m → Prop) (v : Lead A m) :=
  DensePart (D.law m) (fun i w => G (D.joins i w)) v

omit [FiniteDimensional ℝ E] in
lemma Second.skipped (hq : D.Second q s) :
    pct q (fun v => ¬ D.booked G v) ≤ 2*pct (D.law m) (fun w => ¬G w) := by
  rw [←maps_pct hq.1]
  exact sparse_weight _ _ (fun i w => G (D.joins i w))

abbrev curtain (D : SIFS A E) (q : Law (Lead A m)) (n : ℕ) [Nonempty (Fin n)] :=
  indep q (indep (D.law m) (uniform (Fin n)))

def cut (D : SIFS A E) (G : W A m → Prop) (qv : Lead A m → W A m → Prop)
    (w : Lead A m × W A m × Fin n) := D.booked G w.1 ∧ qv w.1 w.2.1

def sweep (D : SIFS A E) (X : W A m → E) (u : Fin n → E)
    (w : Lead A m × W A m × Fin n) := X (D.joins w.1 w.2.1)+u w.2.2

lemma Outer.combine_bound (hx : D.Outer X s) (hq : D.Second q s)
    (hs : 0 < s) (h₁ : s ≤ 1) (hC : 0 ≤ C) (hR : 0 ≤ R) (hM : 0 ≤ M)
    (U : Spin E) (arc : ShortArc H z R (2*(C+R)) s n)
    (hg : Narrow (D.law m) D.B G (D.aperture C R*s) P)
    (hsplit : ∀ v, 0 < q.p v → Narrow (D.law m)
      (fun w => shadow (line (U arc.v)) (X (D.joins v w))) (qv v) (C*s^2+s^2*R) M) :
    Narrow (D.curtain q n) (D.sweep X (fun i => U (arc.g i z))) (D.cut G qv)
      (C*s^2) (M*(n:ℝ)⁻¹*(2*P)) := by
  intro b
  have hh := hx.wide hs.le h₁ hg (b-U z)
  rw [←maps_pct hq.1] at hh
  rw [curtain,pct_prod]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hh
    (by norm_num : (0:ℝ) ≤ 2)) (by positivity : 0 ≤ M*(n:ℝ)⁻¹))
  refine dense_estimate q (D.law m) (fun v w => G (D.joins v w))
    (fun v w => ‖X (D.joins v w)-(b-U z)‖ ≤ (6*D.radius+C+2*R)*s)
    (by positivity) (fun i hi => ?_) (fun i hi hp => ?_)
  · have he := arc.positioned (Y:=X ∘ D.joins i) U (hsplit i hi) b
    exact (pct_mono _ fun _ hw => ⟨hw.1.2,hw.2⟩).trans he
  obtain ⟨⟨w,j⟩,hw,hb⟩ := pct_witness hp
  exact ⟨hw.1,hx.hit (hq.2 i hi) hs.le h₁ hC hR U arc (i:=j) (w:=w) hb⟩

end SIFS

end SimilarityDimension
