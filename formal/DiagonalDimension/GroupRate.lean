import DiagonalDimension.RegroupWords

/-! Laws and rates transform exactly under blocking, including the signs of every coordinate. -/
noncomputable section
namespace DiagonalDimension
open Finset
open scoped Classical
open PadicOverlap PadicOverlap.Law
open DiagonalOverlap

open Filter Topology

lemma scale_rate {f g : ℕ → ℝ} {s r : ℝ} {m : ℕ} (hm : 0 < m)
    (hf : Tendsto (fun n : ℕ => f n / n) atTop (𝓝 s))
    (hg : Tendsto (fun n : ℕ => g n / n) atTop (𝓝 r))
    (he : ∀ n, g n = f (n*m)) : r = m * s := by
  have hh : Tendsto (fun n : ℕ => n*m) atTop atTop := by
    refine tendsto_atTop.2 fun k => ?_
    filter_upwards [eventually_ge_atTop k] with n hn
    exact hn.trans (Nat.le_mul_of_pos_right _ hm)
  refine tendsto_nhds_unique hg (((hf.comp hh).const_mul (m:ℝ)).congr' ?_)
  filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
  simp only [Function.comp_def,he,Nat.cast_mul]
  field_simp

variable {A I : Type*} [Fintype A] {m n : ℕ}

namespace DIFS
variable (D : DIFS A I)

variable [Fintype I] (S : Finset I)

lemma group_E (hm : 0 < m) (n : ℕ) : (D.group hm).E S n = D.E S (n*m) := by
  apply H_law
  intro f
  exact D.group_law hm n (fun l b => f (l,keep S b))

lemma group_F (hm : 0 < m) (n : ℕ) : (D.group hm).F S n = D.F S (n*m) := by
  apply CE_law
  intro f
  exact D.group_law hm n (fun l b => f l (grid l (keep S b)))

lemma group_R (hm : 0 < m) : (D.group hm).R S = m * D.R S :=
  scale_rate hm (D.E_limit S) ((D.group hm).E_limit S) (D.group_E S hm)

lemma group_s (hm : 0 < m) : (D.group hm).s S = m * D.s S :=
  scale_rate hm (D.F_limit S) ((D.group hm).F_limit S) (D.group_F S hm)

lemma group_strict (hs : D.Strict S) (hm : 0 < m) : (D.group hm).Strict S := by
  intro i hi
  rw [group_s,group_s,group_chi,←mul_add]
  exact mul_lt_mul_of_pos_left (hs i hi) (Nat.cast_pos.mpr hm)

end DIFS

end DiagonalDimension
