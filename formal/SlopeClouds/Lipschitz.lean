import SlopeClouds.Set

noncomputable section
namespace SlopeClouds
open Finset Metric Filter Topology
open scoped Classical NNReal ENNReal

variable {p j i j' i' : ℕ} {t t' : ℝ} {x y : Plane}

lemma residual_side (hi' : i' < rows p)
    (ht : t ∈ C) (ht' : t' ∈ C) (hii : i < i') :
    |((i:ℝ)+t)*q (2*p) - ((i':ℝ)+t')*q (2*p)| ≤
    |dot (2*p) i t - dot (2*p) i' t'| := by
  have h : (i:ℝ)+1 ≤ i' := by exact_mod_cast hii
  have h' : (i:ℝ)+t ≤ i'+t' := by linarith [(C_mem ht).2,(C_mem ht').1]
  rw [abs_of_nonpos (sub_nonpos.mpr (mul_le_mul_of_nonneg_right h' (q_pos _).le))]
  apply le_trans _ (neg_le_abs _)
  unfold dot
  have h₁ := bead_order (2*p) hii.le hi'
  linarith [mul_le_mul_of_nonneg_right h (q_pos (2*p)).le,q_pos (2*p)]

lemma residual (hi : i < rows p) (hi' : i' < rows p)
    (ht : t ∈ C) (ht' : t' ∈ C) :
    |((i:ℝ)+t)*q (2*p) - ((i':ℝ)+t')*q (2*p)| ≤
    |dot (2*p) i t - dot (2*p) i' t'| := by
  rcases lt_trichotomy i i' with h|rfl|h
  · exact residual_side hi' ht ht' h
  · unfold dot
    exact le_of_eq (congrArg abs (by ring))
  · rw [abs_sub_comm,abs_sub_comm (dot _ _ _)]
    exact residual_side hi ht' ht h

lemma same_label (hj : j < divisions p) (hi : i < rows p) (hi' : i' < rows p)
    (ht : t ∈ C) (ht' : t' ∈ C) :
    |height p j i t - height p j i' t'| ≤
    2*|ordinate p j i t - ordinate p j i' t'| := by
  let a := ((i:ℝ)+t)*q (2*p) - ((i':ℝ)+t')*q (2*p)
  let b := dot (2*p) i t - dot (2*p) i' t'
  have ha : |a| ≤ |b| := residual hi hi' ht ht'
  have hb : |slope p j * b| ≤ |b| := by
    rw [abs_mul,abs_of_nonneg (slope_lt hj).1]
    exact mul_le_of_le_one_left (abs_nonneg _) (slope_lt hj).2.le
  have hc : |a-slope p j*b| ≤ 2*|b| := by linarith [abs_sub a (slope p j*b)]
  rw [show height p j i t - height p j i' t' = q (5*p)*(a-slope p j*b)
      by unfold height a b;ring,
      show ordinate p j i t - ordinate p j i' t' = q (5*p)*b by unfold ordinate b;ring,
      abs_mul,abs_mul (q _) b]
  linarith [mul_le_mul_of_nonneg_left hc (abs_nonneg (q (5*p)))]

lemma same_sheet (hx : x ∈ sheet p) (hy : y ∈ sheet p) :
    |x 0-y 0| ≤ 2*|x 1-y 1| := by
  obtain ⟨j,hj,i,hi,t,ht,rfl⟩ := sheet_mem.mp hx
  obtain ⟨j',hj',i',hi',t',ht',rfl⟩ := sheet_mem.mp hy
  simp only [graph_fst,graph_snd]
  by_cases e : j = j'
  · subst j'
    exact same_label hj hi hi' ht ht'
  have hd := dot_diff (n:=4*p) hj hj' e (dot_mem (2*p) i (C_mem ht))
    (dot_mem (2*p) i' (C_mem ht'))
  have hb : 2*q (5*p) ≤ |ordinate p j i t-ordinate p j' i' t'| := by
    rw [span_ordinate,span_ordinate,add_sub_add_left_eq_sub,← mul_sub,abs_mul,
      abs_of_pos (q_pos _),q_14]
    linarith [mul_le_mul_of_nonneg_left hd (q_pos p).le]
  linarith [height_bound hj hi ht,height_bound hj' hi' ht',
    abs_sub (height p j i t) (height p j' i' t'),q_pos (5*p)]

lemma across_sheet {m : ℕ} (hx : x ∈ sheet p) (hy : y ∈ sheet m) (h : p < m) :
    |x 0-y 0| ≤ 2*|x 1-y 1| := by
  obtain ⟨a,b,_⟩ := sheet_bounds hx
  obtain ⟨c,_,d⟩ := sheet_bounds hy
  have he := q_anti (show p+1 ≤ m from h)
  rw [q_succ] at he
  linarith [abs_sub (x 0) (y 0),le_abs_self (x 1-y 1),q_pos m]

lemma K_bound (hx : x ∈ K) : |x 0| ≤ 2*|x 1| := by
  rcases K_mem.mp hx with rfl|⟨p,hp,h⟩
  · simp
  obtain ⟨a,b,_⟩ := sheet_bounds h
  linarith [le_abs_self (x 1),q_pos p]

lemma K_lip (hx : x ∈ K) (hy : y ∈ K) : |x 0-y 0| ≤ 2*|x 1-y 1| := by
  rcases K_mem.mp hx with rfl|⟨p,hp,h⟩
  · simpa using K_bound hy
  rcases K_mem.mp hy with rfl|⟨m,hm,g⟩
  · simpa using K_bound hx
  rcases lt_trichotomy p m with h'|rfl|h'
  · exact across_sheet h g h'
  · exact same_sheet h g
  · rw [abs_sub_comm,abs_sub_comm (x 1)]
    exact across_sheet g h h'

end SlopeClouds
