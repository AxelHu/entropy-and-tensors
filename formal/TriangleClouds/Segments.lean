import TriangleClouds.Words
import TriangleClouds.Cover

noncomputable section
namespace TriangleClouds
open Finset Metric Filter Topology
open scoped Classical NNReal ENNReal

lemma translate (t : ℝ) (w : List Letter) (x : Space) :
    word t w x = word t w 0 + t^w.length • x := by
  induction w with
  | nil => simp
  | cons i w ih =>
    rw [word_cons,word_cons,F,F,ih,List.length_cons,pow_succ',mul_smul,smul_add]
    exact add_right_comm _ _ _

variable {K : Set Space} {t : ℝ}

lemma vertical_approx (ht : 0 < t) (h₁ : 1/2 ≤ t) (hf : Fixed (F t) K) (hz : 0 ∈ K)
    (n : ℕ) {y : ℝ} (h : y ∈ Set.Icc (0:ℝ) 1) :
    ∃ x ∈ K, dist (y • north) x ≤ t^n := by
  induction n generalizing y with
  | zero =>
    refine ⟨0,hz,?_⟩
    have hn : ‖north‖ = 1 := by rw [←dist_zero_right,north_dist]
    simpa only [dist_zero_right,norm_smul,Real.norm_eq_abs,abs_of_nonneg h.1,hn,mul_one,pow_zero]
      using h.2
  | succ n ih =>
    obtain ⟨i,z,hz',he⟩ : ∃ i z, z ∈ Set.Icc (0:ℝ) 1 ∧ y • north = F t i (z • north) := by
      by_cases hu : y ≤ t
      · refine ⟨some false,y/t,⟨div_nonneg h.1 ht.le,(div_le_one ht).mpr hu⟩,?_⟩
        simp [F,digit,smul_smul,mul_div_cancel₀ _ ht.ne']
      · refine ⟨none,(y-(1-t))/t,⟨div_nonneg (by linarith) ht.le,
          (div_le_one ht).mpr (by linarith [h.2])⟩,?_⟩
        rw [F,digit,smul_smul,mul_div_cancel₀ _ ht.ne',←add_smul,sub_add_cancel]
    obtain ⟨x,hx,e⟩ := ih hz'
    exact ⟨F t i x,hf.step i hx,by
      rw [he,sim ht,pow_succ']
      exact mul_le_mul_of_nonneg_left e ht.le⟩

lemma vertical (ht : 0 < t) (h₁ : 1/2 ≤ t) (h₂ : t < 1)
    (hf : Fixed (F t) K) (hz : 0 ∈ K) {y : ℝ} (h : y ∈ Set.Icc (0:ℝ) 1) :
    y • north ∈ K := by
  rw [← hf.compact.isClosed.closure_eq,Metric.mem_closure_iff]
  intro ε hε
  obtain ⟨n,hn⟩ := crossed ht h₂ (half_pos hε)
  obtain ⟨x,hx,he⟩ := vertical_approx ht h₁ hf hz n h
  exact ⟨x,hx,he.trans_lt (hn.trans_lt (half_lt_self hε))⟩

end TriangleClouds
