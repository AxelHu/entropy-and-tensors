import TriangleClouds.Axis
import TriangleClouds.Cluster

noncomputable section
namespace TriangleClouds
open Finset Metric Filter Topology
open scoped Classical NNReal ENNReal

def width (p : ℝ) := min 1 (sep p) / 4
def fine (p : ℝ) (n : ℕ) := width p * (2:ℝ)⁻¹ ^ n
def speed (p : ℝ) := 2 * p⁻¹

lemma fin_sep {m : ℕ} {i j : Fin m} (h : i ≠ j) : (1 : ℝ) ≤ |(i.val:ℝ) - j.val| := by
  have he := Fin.val_ne_of_ne h
  rcases lt_or_gt_of_ne he with hh|hh
  · have u : (i.val : ℝ)+1 ≤ j.val := by exact_mod_cast hh
    linarith [neg_le_abs ((i.val:ℝ)-j.val)]
  · have u : (j.val : ℝ)+1 ≤ i.val := by exact_mod_cast hh
    linarith [le_abs_self ((i.val:ℝ)-j.val)]

variable {p : ℝ} (hp : Root p) {K : Set Space}
include hp

lemma Root.width_pos : 0 < width p := by
  have := hp.sep_pos
  unfold width; positivity

lemma Root.small_pos (n : ℕ) : 0 < fine p n :=
  mul_pos hp.width_pos (by positivity)

lemma Root.speed_gt : 1 < speed p := by unfold speed; linarith [hp.large]

lemma Root.small_sep (n : ℕ) :
    2 * fine p n < (2:ℝ)⁻¹ ^ n ∧ 2 * fine p n < sep p * (2:ℝ)⁻¹ ^ n := by
  have h₁ : 2*width p < 1 := by unfold width; linarith [min_le_left (1:ℝ) (sep p)]
  have h₂ : 2*width p < sep p := by unfold width; linarith [min_le_right (1:ℝ) (sep p),hp.sep_pos]
  unfold fine
  rw [← mul_assoc]
  exact ⟨mul_lt_of_lt_one_left (by positivity) h₁,mul_lt_mul_of_pos_right h₂ (by positivity)⟩

lemma count (hf : Fixed (F p⁻¹) K) (hz : 0 ∈ K) (n : ℕ) :
    ∃ x ∈ K, (speed p ^ n)^2 / 3 ≤
      (N (K ∩ closedBall x (2*(p⁻¹)^n)) (fine p n):ℝ) := by
  have ht := pow_pos hp.invpos n
  obtain ⟨S,hS,i,_,hi⟩ := cluster (axis (n := n) p) (axis_le hp)
    ht (pow_le_one₀ hp.invpos.le hp.lt.le)
  have hsize : speed p ^ n / 3 ≤ (S.card:ℝ) := by
    simpa [Index,Fintype.card_fun,speed,mul_pow] using hS
  let m := ⌊speed p ^ n⌋₊+1
  have hm : speed p ^ n ≤ (m:ℝ) := by
    unfold m
    push_cast
    exact (Nat.lt_floor_add_one _).le
  let x : Space := !₂[axis p i,0]
  refine ⟨x,axis_point hp hf hz i le_rfl ht.le,?_⟩
  let z (j : Fin m) := (j.val:ℝ) * (2:ℝ)⁻¹ ^ n
  have hz' (j : Fin m) : 0 ≤ z j ∧ z j ≤ (p⁻¹)^n := by
    have hu : (j.val:ℝ) ≤ speed p ^ n :=
      (Nat.cast_le.mpr (Nat.le_of_lt_succ j.isLt)).trans
        (Nat.floor_le (pow_nonneg (by linarith [hp.speed_gt] : 0 ≤ speed p) _))
    refine ⟨by unfold z; positivity, (mul_le_mul_of_nonneg_right hu (by positivity :
      0 ≤ (2:ℝ)⁻¹^n)).trans_eq ?_⟩
    rw [←mul_pow,speed]
    congr 1
    ring
  let g : S × Fin m → Space := fun a => !₂[axis p a.1.val, z a.2]
  have hg (a : S × Fin m) : g a ∈ K ∩ closedBall x (2*(p⁻¹)^n) := by
    refine ⟨axis_point hp hf hz a.1.val (hz' _).1 (hz' _).2,mem_closedBall.mpr ?_⟩
    rw [← sq_le_sq₀ dist_nonneg (by positivity),dist_sq]
    have u := sq_le_sq.mpr ((hi a.1.val a.1.property).trans (le_abs_self _))
    have v := pow_le_pow_left₀ (hz' a.2).1 (hz' a.2).2 2
    simp [g,x,-inv_pow]
    nlinarith [sq_nonneg ((p⁻¹)^n)]
  have hs (a b : S × Fin m) (h : a ≠ b) : 2*fine p n < dist (g a) (g b) := by
    by_cases he : a.1.val = b.1.val
    · have hne : a.2 ≠ b.2 := fun e => h (Prod.ext (Subtype.ext he) e)
      refine lt_of_lt_of_le (hp.small_sep n).1 (le_trans ?_ (coord_le (g a) (g b) 1))
      change (2:ℝ)⁻¹ ^ n ≤ |z a.2 - z b.2|
      unfold z
      rw [← sub_mul,abs_mul,abs_of_pos (by positivity : 0 < (2:ℝ)⁻¹ ^ n)]
      exact le_mul_of_one_le_left (by positivity) (fin_sep hne)
    · exact lt_of_lt_of_le (hp.small_sep n).2
        ((axis_sep hp he).trans (coord_le (g a) (g b) 0))
  have he : externalCoveringNumber (fine p n).toNNReal
      (K ∩ closedBall x (2*(p⁻¹)^n)) ≠ ⊤ :=
    ne_top_of_le_ne_top (ENat.coe_ne_top _) (grid x K (hp.small_pos n))
  have hc := ENat.toNat_le_toNat (pack_lower (hp.small_pos n).le g hg hs) he
  rw [ENat.toNat_coe,Fintype.card_prod,Fintype.card_fin,Fintype.card_coe] at hc
  have hu := mul_le_mul hsize hm (by linarith [one_le_pow₀ hp.speed_gt.le (n:=n)]) (by positivity)
  rw [sq,mul_div_right_comm]
  exact hu.trans (by unfold N; exact_mod_cast hc)

end TriangleClouds
