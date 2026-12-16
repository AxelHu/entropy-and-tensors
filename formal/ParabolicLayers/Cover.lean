import ParabolicLayers.Support
import ParabolicLayers.Fibres

/-! Explicit bounded covers in the original, curved coordinates. -/

noncomputable section
namespace ParabolicLayers
open Finset Metric MeasureTheory Filter Topology
open scoped Classical

abbrev Rows (n : ℕ) := Fin (4^n)

def pivot {n : ℕ} (i : Rows n) := (i.val:ℝ) * mesh n

def centre {n : ℕ} (w : Rows n × Bits n) := bend (pivot w.1,Z w.2)

lemma scale_mod (n : ℕ) : mesh n * 4^n = 1 := by
  rw [mesh,one_div,inv_mul_cancel₀ (by positivity)]

lemma find_row {x : ℝ} (hx : 0 ≤ x) (hx' : x ≤ 1) (n : ℕ) :
    ∃ i : Rows n, 0 ≤ pivot i ∧ pivot i ≤ 1 ∧ |x - pivot i| ≤ mesh n := by
  have ht : 0 < (4:ℕ)^n := by positivity
  let j := ⌊x*(4:ℝ)^n⌋₊
  have hle : (j:ℝ) ≤ x*(4:ℝ)^n := Nat.floor_le (by positivity)
  have hlt : x*(4:ℝ)^n < j+1 := Nat.lt_floor_add_one _
  obtain ⟨i,hi,hj⟩ : ∃ i : Rows n, (i.val:ℝ) ≤ x*4^n ∧ x*4^n ≤ (i.val:ℝ)+1 := by
    by_cases h : j < (4:ℕ)^n
    · exact ⟨⟨j,h⟩,hle,hlt.le⟩
    let i : Rows n := ⟨4^n-1,by omega⟩
    refine ⟨i,le_trans ?_ hle,?_⟩
    · exact_mod_cast (i.isLt.le.trans (le_of_not_gt h))
    · have hh : ((i.val:ℝ)+1) = (4:ℝ)^n := by
        exact_mod_cast (show i.val + 1 = (4:ℕ)^n by dsimp [i]; omega)
      rw [hh]
      exact mul_le_of_le_one_left (by positivity) hx'
  have hh : pivot i ≤ x := by
    rw [pivot,mesh,mul_one_div,div_le_iff₀ (by positivity)]
    exact hi
  refine ⟨i,mul_nonneg (Nat.cast_nonneg _) (mesh_pos n).le,hh.trans hx',?_⟩
  rw [abs_of_nonneg (sub_nonneg.mpr hh),sub_le_iff_le_add,pivot,←one_add_mul,mesh,
    mul_one_div,le_div_iff₀ (by positivity)]
  linarith

lemma plane_cover_pt (n : ℕ) (p : Plane) (hp : 0 ≤ p.1 ∧ p.1 ≤ 1)
    (k : Bits n) (hz : |(straight p).2-Z k| ≤ mesh n) :
    ∃ w : Rows n × Bits n, p ∈ ball (centre w) (4*mesh n) := by
  obtain ⟨i,hi,hj,hx⟩ := find_row hp.1 hp.2 n
  refine ⟨(i,k),mem_ball.mpr ?_⟩
  rw [centre,Prod.dist_eq,max_lt_iff,Real.dist_eq,Real.dist_eq]
  dsimp [bend]
  have hm := mesh_pos n
  refine ⟨by linarith,?_⟩
  have hh : |p.1^2 - pivot i^2| ≤ mesh n * 2 := by
    rw [sq_sub_sq,abs_mul,abs_of_nonneg (add_nonneg hp.1 hi),mul_comm (mesh n)]
    exact mul_le_mul (by linarith [hp.2]) hx (abs_nonneg _) (by norm_num)
  rw [show p.2 - (Z k + pivot i ^ 2) =
    ((straight p).2-Z k)+(p.1^2-pivot i^2) by dsimp [straight]; ring]
  exact (abs_add_le _ _).trans_lt (by linarith)

lemma plane_cover (n : ℕ) :
    ∀ᵐ p ∂μ, ∃ w : Rows n × Bits n, p ∈ ball (centre w) (4*mesh n) := by
  let S := (⋃ w : Rows n × Bits n, ball (centre w) (4*mesh n))ᶜ
  have hS : MeasurableSet S := (MeasurableSet.iUnion (fun _ => measurableSet_ball)).compl
  have hz (w : Word n) : μ.real (act w ⁻¹' S) = 0 := by
    apply (measureReal_eq_zero_iff).mpr
    apply ae_iff.mp
    filter_upwards [strip] with p hp
    apply Set.mem_iUnion.mpr
    refine plane_cover_pt n _ ?_ (fun l => (w l).2.2) ?_
    · clear hS S
      induction n with
      | zero => simpa [act] using hp.1
      | succ n ih =>
        have hp' := ih (fun l => w l.succ)
        rw [act,List.ofFn_succ,List.foldr_cons]
        change 0 ≤ (act (fun l : Fin n => w l.succ) p).1/2 + u (w 0) ∧
          (act (fun l : Fin n => w l.succ) p).1/2 + u (w 0) ≤ 1
        constructor <;> linarith [u_bounds (w 0)]
    · rw [act_word,straight_bend]
      dsimp only
      rw [add_sub_cancel_right,abs_of_nonneg (div_nonneg hp.2.1 (by positivity))]
      exact div_le_div_of_nonneg_right hp.2.2 (by positivity)
  have h := word_sum n S hS
  simp only [hz,sum_const_zero] at h
  have hh := (measureReal_eq_zero_iff).mp
    ((mul_eq_zero.mp h.symm).resolve_left (by positivity))
  rw [ae_iff]
  refine Eq.trans (congrArg μ ?_) hh
  ext p
  simp [S]

end ParabolicLayers
