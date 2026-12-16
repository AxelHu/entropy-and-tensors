import OscillatingBox.Centres

/-! An explicit four-bit-per-depth packing. -/
noncomputable section
namespace OscillatingBox
open Finset Metric Filter Topology
open scoped Classical NNReal ENNReal

abbrev Index (r : ℕ) := Fin (2^r) × Fin (2^r) × Fin (2^(2*r))

def xx {r : ℕ} (l : Fin (2^(2*r))) := (l.val:ℝ) * s (2*r)

def pts (t : ℝ) (r : ℕ) (i : Index r) : Plane :=
  pt t r i.1.val i.2.1.val (xx i.2.2)

lemma card_index (r : ℕ) : Fintype.card (Index r) = 2^(4*r) := by
  simp only [Index,Fintype.card_prod,Fintype.card_fin,←pow_add]
  congr 1; omega

lemma pts_mem {K : Set Plane} {t : ℝ} (h : Fixed (F t) K) (h0 : (0,0) ∈ K)
    (r : ℕ) (i : Index r) : pts t r i ∈ K := by
  apply family h r i.1.isLt i.2.1.isLt
  apply segment h h0
  exact ⟨mul_nonneg (Nat.cast_nonneg _) (s_nonneg _), (mul_le_mul_of_nonneg_right
    (Nat.cast_le.mpr i.2.2.isLt.le) (s_nonneg _)).trans_eq (nat_mul_s _)⟩

lemma xx_inj {r : ℕ} {i j : Fin (2^(2*r))} (h : |xx i - xx j| ≤ s (2*r) / 8) :
    i = j := by
  have hs := s_pos (2*r)
  unfold xx at h
  rw [←sub_mul,abs_mul,abs_of_pos hs,div_eq_mul_one_div] at h
  rw [mul_comm (s (2*r))] at h
  have h' := abs_le.mp (le_of_mul_le_mul_right h hs)
  apply Fin.ext
  rcases lt_trichotomy i.val j.val with a|a|a
  · have : (i.val:ℝ)+1 ≤ j.val := by exact_mod_cast a
    linarith
  · exact a
  · have : (j.val:ℝ)+1 ≤ i.val := by exact_mod_cast a
    linarith

lemma short {r a b : ℕ} (he : a + b = 3*r) {x y : ℝ}
    (h : |x * s a - y * s a| ≤ 2*s (3*r+4)) : |x-y| ≤ s b / 8 := by
  have hp := s_pos a
  rw [←sub_mul,abs_mul,abs_of_pos hp,← he,s_add,s_add,show s 4 = 1/16 by norm_num [s]] at h
  apply le_of_mul_le_mul_right _ hp
  linarith

lemma pts_sep {r p : ℕ} {t : ℝ} (h : Near t r p)
    (i j : Index r) (hne : i ≠ j) :
    2*s (3*r+4) < dist (pts t r i) (pts t r j) := by
  by_contra! hh
  rcases i with ⟨i,j₀,l⟩
  rcases j with ⟨i',j₀',l'⟩
  simp only [Prod.dist_eq, Real.dist_eq, pts, pt, max_le_iff] at hh
  have hx := short (b:=r) (by omega) hh.1
  have hy := short (b:=2*r) (by omega) hh.2
  have he : i.val = i'.val ∧ j₀.val = j₀'.val := by
    by_contra hn
    have hs := centre_sep h j₀.isLt j₀'.isLt hn
    have hk := s_anti (show r ≤ 2*r by omega)
    rw [abs_le] at hx hy
    apply (not_lt_of_ge hs)
    rw [abs_lt]
    constructor <;> linarith [s_pos r]
  obtain ⟨rfl,rfl⟩ := And.intro (Fin.ext he.1) (Fin.ext he.2)
  rw [add_sub_add_left_eq_sub] at hy
  exact hne (by rw [xx_inj hy])

end OscillatingBox
