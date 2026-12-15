import Mathlib.Data.Real.Sqrt
import Mathlib.Topology.Order.Compact
import Mathlib.Topology.MetricSpace.Lipschitz
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.GCongr

/-!
Finite-site interface. Lengths are normalized by the full diagonal price.
At a regular interior point the planar tangent has horizontal coordinate
−u relative to that point, and height squared f(t)^2−u^2.
The endpoint distances of the planar tangent are a,b. Its semiperimeter
is at most one. We only ask that such points be dense.
-/

noncomputable section
namespace TangentMedian
open Set

def View (D : ℝ) (f : ℝ → ℝ) (t : ℝ) : Prop :=
  ∃ u a b : ℝ, u^2 ≤ f t ^ 2 ∧ 0 ≤ a ∧ 0 ≤ b ∧
    a^2 = f t ^ 2 + t^2 - 2*t*u ∧
    b^2 = f t ^ 2 + (D-t)^2 + 2*(D-t)*u ∧
    D + a + b ≤ 2 ∧
    ∀ z ∈ Icc 0 D, f t ^ 2 + (z-t)^2 + 2*(z-t)*u ≤ f z ^ 2

structure Rail (D : ℝ) (f : ℝ → ℝ) : Prop where
  len : 0 ≤ D
  one : D ≤ 1
  nonneg : ∀ t ∈ Icc 0 D, 0 ≤ f t
  swing : ∀ t ∈ Icc 0 D, ∀ z ∈ Icc 0 D, f t ≤ f z + |t-z|
  across : ∀ θ ∈ Icc 0 1,
    (1-θ)*D + θ*f D + θ*(1-θ)*f 0 ≤ 1
  back : ∀ θ ∈ Icc 0 1,
    (1-θ)*D + θ*f 0 + θ*(1-θ)*f D ≤ 1
  regular : ∀ a b : ℝ, 0 ≤ a → a < b → b ≤ D →
    ∃ t ∈ Ioo a b, View D f t

def Foot (D : ℝ) (f : ℝ → ℝ) (s : ℝ) : Prop :=
  s ∈ Icc 0 D ∧ ∀ t ∈ Icc 0 D, f s ≤ f t

variable {D s t : ℝ} {f : ℝ → ℝ}

lemma Rail.anchor (R : Rail D f) : 0 ∈ Icc (0:ℝ) D ∧ D ∈ Icc (0:ℝ) D :=
  ⟨⟨le_rfl,R.len⟩,⟨R.len,le_rfl⟩⟩

lemma Rail.ends (R : Rail D f) : f 0 ≤ 1 ∧ f D ≤ 1 := by
  constructor
  · simpa using R.back 1 ⟨by norm_num,le_rfl⟩
  · simpa using R.across 1 ⟨by norm_num,le_rfl⟩

lemma Rail.continuous (R : Rail D f) : ContinuousOn f (Icc 0 D) := by
    refine Metric.continuousOn_iff.mpr (fun t ht ε hε => ⟨ε,hε,?_⟩)
    intro u hu he
    rw [Real.dist_eq] at he ⊢
    have l := R.swing u hu t ht
    have r := R.swing t ht u hu
    rw [abs_sub_comm] at r
    exact abs_lt.mpr ⟨by linarith,by linarith⟩

lemma Rail.foot (R : Rail D f) : ∃ s, Foot D f s := by
  obtain ⟨s,h₁,h₂⟩ := isCompact_Icc.exists_isMinOn ⟨0,R.anchor.1⟩ R.continuous
  exact ⟨s,h₁,fun _ ht => h₂ ht⟩

lemma reflected (ht : t ∈ Icc (0:ℝ) D) : D-t ∈ Icc 0 D := by
  exact ⟨sub_nonneg.mpr ht.2,sub_le_self _ ht.1⟩

lemma View.flip (v : View D f t) : View D (fun x => f (D-x)) (D-t) := by
  obtain ⟨u,a,b,hu,ha,hb,ea,eb,hz,h⟩ := v
  dsimp [View]
  rw [sub_sub_cancel]
  refine ⟨-u,b,a,by simpa,hb,ha,by linarith,by linarith,by linarith,?_⟩
  intro x hx
  linarith only [h (D-x) (reflected hx)]

lemma Rail.flip (R : Rail D f) : Rail D (fun x => f (D-x)) := by
  refine ⟨R.len,R.one,fun _ ht => R.nonneg _ (reflected ht),?_,?_,?_,?_⟩
  · intro x hx y hy
    simpa [sub_sub_sub_cancel_left,abs_sub_comm] using R.swing _ (reflected hx) _ (reflected hy)
  · intro θ hθ
    simpa using R.back θ hθ
  · intro θ hθ
    simpa using R.across θ hθ
  · intro x y hx hxy hy
    obtain ⟨t,⟨hl,hr⟩,v⟩ := R.regular (D-y) (D-x) (by linarith) (by linarith) (by linarith)
    exact ⟨D-t,⟨by linarith,by linarith⟩,v.flip⟩

lemma Foot.flip (F : Foot D f s) : Foot D (fun x => f (D-x)) (D-s) := by
  refine ⟨reflected F.1,fun t ht => ?_⟩
  simpa using F.2 _ (reflected ht)

end TangentMedian
