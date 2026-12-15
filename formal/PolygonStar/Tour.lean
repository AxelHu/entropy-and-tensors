import PolygonStar.Charges
import Mathlib.Data.Fin.Tuple.Sort
open Real Finset
noncomputable section
namespace PolygonStar
set_option maxHeartbeats 1100000

/-- The endpoint indexed by n repeats the first direction after a full turn. -/
structure Tour (n : ℕ) where
  pos : 0 < n
  u : ℕ → ℝ
  mono : ∀ {i j : ℕ}, i ≤ j → u i ≤ u j
  close : u n = u 0 + 2*π
  xc : ∑ i ∈ range n, cos (u i) = 0
  ys : ∑ i ∈ range n, sin (u i) = 0

namespace Tour
variable {n : ℕ} (g : Tour n)

lemma short {i : ℕ} (hi : i < n) : g.u (i+1) - g.u i ≤ π := by
  by_contra! h
  let p := half (g.u i) (g.u (i+1))
  have hl : g.u 0 ≤ g.u i := g.mono (Nat.zero_le _)
  have hu : g.u (i+1) ≤ g.u 0+2*π := by rw [← g.close]; exact g.mono hi
  have hx (j : ℕ) (hj : j ∈ range n) : 0 < -cos (g.u j-p) := by
    apply neg_pos.mpr
    rcases lt_or_ge i j with hd|hd
    · have h1 : g.u (i+1) ≤ g.u j := g.mono hd
      have h2 : g.u j ≤ g.u 0+2*π := by rw [← g.close]; exact g.mono (mem_range.mp hj).le
      apply cos_neg_of_pi_div_two_lt_of_lt <;> unfold p half <;> linarith
    · have h1 : g.u j ≤ g.u i := g.mono hd
      have h2 : g.u 0 ≤ g.u j := g.mono (Nat.zero_le _)
      rw [← cos_neg,neg_sub]
      apply cos_neg_of_pi_div_two_lt_of_lt <;> unfold p half <;> linarith
  have hpos := sum_pos hx ⟨0,mem_range.mpr g.pos⟩
  simp only [cos_sub,sum_neg_distrib,sum_add_distrib,← sum_mul,g.xc,g.ys,zero_mul,zero_add,
    neg_zero,lt_self_iff_false] at hpos

lemma step {i : ℕ} (hi : i < n) :
    0 ≤ turn (g.u i) (g.u (i+1)) ∧ turn (g.u i) (g.u (i+1)) ≤ π/4 := by
  unfold turn
  constructor
  · exact div_nonneg (sub_nonneg.mpr (g.mono (Nat.le_succ i))) (by norm_num)
  · exact div_le_div_of_nonneg_right (g.short hi) (by norm_num)

lemma full : ∑ i ∈ range n, turn (g.u i) (g.u (i+1)) = π/2 := by
  simp only [turn,← sum_div,sum_range_sub,g.close]
  ring

lemma slopes : 0 < ∑ i ∈ range n, tan (turn (g.u i) (g.u (i+1))) := by
  apply sum_pos'
  · intro i hi
    exact (acute (g.step (mem_range.mp hi)).1 (g.step (mem_range.mp hi)).2).2.1
  have h : ∃ i ∈ range n, 0 < turn (g.u i) (g.u (i+1)) := by
    by_contra! h
    have hh := sum_nonpos h
    rw [g.full] at hh
    linarith [pi_pos]
  obtain ⟨i,hi,hi'⟩ := h
  exact ⟨i,hi,tan_pos_of_pos_of_lt_pi_div_two hi' (by linarith [(g.step (mem_range.mp hi)).2])⟩

end Tour

theorem order {ι : Type*} [Fintype ι] {n : ℕ} (hc : Fintype.card ι = n) (hn : 0 < n)
    (x : ι → ℝ) (hx : ∑ i, cos (x i) = 0) (hy : ∑ i, sin (x i) = 0) :
    ∃ (g : Tour n) (e : Fin n ≃ ι), ∀ i : Fin n,
      cos (g.u i) = cos (x (e i)) ∧ sin (g.u i) = sin (x (e i)) := by
  have hex (i : ι) : ∃ v : ℝ, v ∈ Set.Ico 0 (2*π) ∧
      cos v = cos (x i) ∧ sin v = sin (x i) := by
    obtain ⟨m,h,_⟩ := existsUnique_sub_zsmul_mem_Ico (by positivity : 0 < 2*π) (x i) 0
    simp only [zero_add,zsmul_eq_mul] at h
    exact ⟨_,h,cos_sub_int_mul_two_pi _ _,sin_sub_int_mul_two_pi _ _⟩
  choose v hv hc' hs' using hex
  let a := (Fintype.equivFinOfCardEq hc).symm
  let e := (Tuple.sort (v ∘ a)).trans a
  have hm : Monotone (v ∘ e) := Tuple.monotone_sort (v ∘ a)
  let u := fun i : ℕ => if h : i < n then v (e ⟨i,h⟩) else v (e ⟨0,hn⟩)+2*π
  have hu (i : Fin n) : u i = v (e i) := by simp [u,i.isLt]
  refine ⟨⟨hn,u,?_,?_,?_,?_⟩,e,fun i => ?_⟩
  · intro i j hij
    dsimp [u]
    split <;> split
    · exact hm (show (⟨i,_⟩ : Fin n) ≤ ⟨j,_⟩ from hij)
    · exact (hv _).2.le.trans (le_add_of_nonneg_left (hv _).1)
    · omega
    · exact le_rfl
  · simp [u,hn]
  · rw [← Fin.sum_univ_eq_sum_range]
    simp_rw [hu,hc']
    exact (Equiv.sum_comp e (fun i => cos (x i))).trans hx
  · rw [← Fin.sum_univ_eq_sum_range]
    simp_rw [hu,hs']
    exact (Equiv.sum_comp e (fun i => sin (x i))).trans hy
  · dsimp only
    rw [hu,hc',hs']
    exact ⟨rfl,rfl⟩
end PolygonStar
