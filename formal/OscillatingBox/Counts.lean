import OscillatingBox.Cover

/-! Uniform bounds and the segment lower bound for the external covering number. -/
noncomputable section
namespace OscillatingBox
open Finset Metric Filter Topology
open scoped Classical NNReal ENNReal

variable {E : Type*} [MetricSpace E] {K : Set E}

def N (K : Set E) (ε : ℝ) := (externalCoveringNumber ε.toNNReal K).toNat

lemma s_radius (n : ℕ) : (s n).toNNReal = radius n := by
  ext; simp [s_nonneg]

structure Regular (K : Set E) : Prop where
  ne : K.Nonempty
  six : ∀ n, Budget n (6^n) K

lemma Regular.finite (h : Regular K) (n : ℕ) :
    externalCoveringNumber (radius n) K ≠ ⊤ :=
  ne_top_of_le_ne_top (by simp) (h.six n).upper

lemma N_of_budget {n u : ℕ} (h : Budget n u K) : N K (s n) ≤ u := by
  rw [N,s_radius]
  simpa using ENat.toNat_le_toNat h.upper (by simp)

lemma Regular.cast_N (h : Regular K) (n : ℕ) :
    ((N K (s n)):ℕ∞) = externalCoveringNumber (radius n) K := by
  rw [N,s_radius,ENat.coe_toNat (h.finite _)]

lemma Regular.one_le (h : Regular K) (n : ℕ) : 1 ≤ N K (s n) := by
  have h' : (1:ℕ∞) ≤ ↑(N K (s n)) := by
    rw [h.cast_N]
    exact ENat.one_le_iff_ne_zero.mpr (externalCoveringNumber_pos_iff.mpr h.ne).ne'
  exact_mod_cast h'

lemma Regular.anti {x : ℝ} {n : ℕ} (h : Regular K) (hx : s n ≤ x) :
    N K x ≤ N K (s n) := by
  have he : radius n ≤ x.toNNReal := by rw [← s_radius]; exact Real.toNNReal_mono hx
  rw [N,N,s_radius]
  exact ENat.toNat_le_toNat (externalCoveringNumber_anti he) (h.finite _)

lemma crossed {x : ℝ} (hx : 0 < x) : ∃ n : ℕ, s n ≤ x := by
  obtain ⟨n,hn⟩ := (s_tendsto.eventually (gt_mem_nhds hx)).exists
  exact ⟨n,hn.le⟩

lemma Regular.reverse {x : ℝ} {n : ℕ} (h : Regular K) (hx : x ≤ s n) (hp : 0 < x) :
    N K (s n) ≤ N K x := by
  obtain ⟨m,hm⟩ := crossed hp
  have he : x.toNNReal ≤ radius n := by rw [← s_radius];exact Real.toNNReal_mono hx
  have hm' : radius m ≤ x.toNNReal := by rw [←s_radius];exact Real.toNNReal_mono hm
  rw [N,N,s_radius]
  exact ENat.toNat_le_toNat (externalCoveringNumber_anti he)
    (ne_top_of_le_ne_top (h.finite m) (externalCoveringNumber_anti hm'))

lemma line_count {t : ℝ} {K : Set Plane} (hf : Fixed (F t) K) (h0 : (0,0) ∈ K)
    (r : ℕ) : ((2^r:ℕ):ℕ∞) ≤ externalCoveringNumber (radius (r+2)) K := by
  let f := fun i : Fin (2^r) => ((i.val:ℝ)*s r,(i.val:ℝ)*s r)
  rw [← Fintype.card_fin (2^r)]
  refine pack_lower f ?_ ?_
  · intro i
    exact segment hf h0 ⟨mul_nonneg (Nat.cast_nonneg _) (s_nonneg _),
      (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr i.isLt.le) (s_nonneg _)).trans_eq
        (nat_mul_s _)⟩
  · intro i j hij
    have ht : 1 ≤ |(i.val:ℝ)-j.val| := by
      rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hij) with h|h
      · have he : (i.val:ℝ)+1 ≤ j.val := by exact_mod_cast h
        exact le_trans (by linarith) (neg_le_abs _)
      · have he : (j.val:ℝ)+1 ≤ i.val := by exact_mod_cast h
        exact le_trans (by linarith) (le_abs_self _)
    simp only [f,Prod.dist_eq,Real.dist_eq,max_self,←sub_mul,abs_mul,abs_of_pos (s_pos r)]
    rw [s_add,show s 2 = 1/4 by norm_num [s]]
    nlinarith [s_pos r]

end OscillatingBox
