import DiagonalDimension.Coupling

/-! The actual coding map: measurable limit of all finite affine prefixes. -/
noncomputable section
namespace DiagonalDimension
open Finset
open scoped Classical
open PadicOverlap PadicOverlap.Law
open DiagonalOverlap

open Metric MeasureTheory Filter Topology

variable {A I : Type*} [Fintype A] {m n : ℕ}

def initial (n : ℕ) (ω : ℕ → A) : W A n := fun i => ω i.val

omit [Fintype A] in
lemma initial_cat (n m : ℕ) (ω : ℕ → A) :
    initial (n+m) ω = cat (initial n ω,fun i : Fin m => ω (n+i.val)) := by
  funext i
  refine Fin.addCases (fun j => ?_) (fun j => ?_) i
  · rw [cat,Fin.append_left]
    rfl
  rw [cat,Fin.append_right]
  rfl

omit [Fintype A] in
lemma initial_meas [MeasurableSpace A] (n : ℕ) :
    Measurable (initial (A:=A) n) :=
  measurable_pi_lambda _ fun i => measurable_pi_apply i.val

namespace DIFS
variable (D : DIFS A I) [Fintype I] (ω : ℕ → A)

lemma later_bound (h : n ≤ m) (i : I) :
    |D.B (initial m ω) i - D.B (initial n ω) i| ≤
      D.radius * |D.L (initial n ω) i| := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le h
  rw [initial_cat,D.B_cat,Pi.add_apply,add_sub_cancel_left,Pi.mul_apply,
    abs_mul,mul_comm (D.radius:ℝ)]
  exact mul_le_mul_of_nonneg_left (D.Bcap _ i) (abs_nonneg _)

lemma code_exists : ∃ z, Tendsto (fun n => D.B (initial n ω)) atTop (𝓝 z) := by
  apply cauchySeq_tendsto_of_complete
  apply cauchySeq_of_le_tendsto_0' (fun n : ℕ => (D.radius:ℝ) * D.shrink^n)
  · intro n m he
    rw [dist_comm]
    have := D.shrink_pos
    apply (dist_pi_le_iff (by positivity)).mpr
    intro i
    rw [Real.dist_eq]
    exact (D.later_bound ω he i).trans
      (mul_le_mul_of_nonneg_left (D.L_decay _ i) (Nat.cast_nonneg _))
  simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one D.shrink_pos.le
    D.shrink_lt).const_mul (D.radius:ℝ)

def code := (D.code_exists ω).choose

theorem code_limit : Tendsto (fun n => D.B (initial n ω)) atTop (𝓝 (D.code ω)) :=
  (D.code_exists ω).choose_spec

lemma code_tube (n : ℕ) : D.code ω ∈ tube D.radius (D.L (initial n ω)) (D.B (initial n ω)) := by
  intro i
  apply le_of_tendsto (((D.code_limit ω).apply_nhds i).sub_const _).abs
  exact (eventually_ge_atTop n).mono fun m hm => D.later_bound ω hm i

lemma code_meas [MeasurableSpace A] [MeasurableSingletonClass A] :
    Measurable D.code := by
  refine measurable_of_tendsto_metrizable (f:=fun n ω => D.B (initial n ω))
    (fun n => (measurable_of_finite D.B).comp (initial_meas n)) ?_
  exact tendsto_pi_nhds.mpr (fun z => D.code_limit z)

end DIFS

end DiagonalDimension
