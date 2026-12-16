import PeakPressure.Transverse

/-! Uniform bounds supplied by finiteness; no quantitative parameters needed in the geometric theorem. -/
noncomputable section
open Finset
namespace PeakPressure
set_option maxHeartbeats 1200000
variable {ι : Type*}

namespace Family
variable [Fintype ι] [Nonempty ι] {L : Family ι} {K : Set (ℝ × ℝ)} {R d : ℝ}

theorem constants (ha : ∀ i, 0 < L.A i) (hb : ∀ i, 0 < L.B i) :
    ∃ l U J : ℝ, 0 < l ∧ 0 ≤ U ∧ 0 ≤ J ∧ (∀ i, l ≤ L.A i) ∧ (∀ i, l ≤ L.B i) ∧
      (∀ i, L.A i ≤ U) ∧ (∀ i, L.B i ≤ U) ∧ (∀ i, |L.c i| ≤ dy (-L.B i) * J) := by
  let a := fun i => min (L.A i) (L.B i)
  let b := fun i => max (L.A i) (L.B i)
  let j := fun i => |L.c i| / dy (-L.B i)
  obtain ⟨x,_,hx⟩ := exists_min_image univ a univ_nonempty
  obtain ⟨y,_,hy⟩ := exists_max_image univ b univ_nonempty
  obtain ⟨z,_,hz⟩ := exists_max_image univ j univ_nonempty
  refine ⟨a x,b y,j z,lt_min (ha x) (hb x), (ha y).le.trans (le_max_left _ _),
    div_nonneg (abs_nonneg _) (dy_pos _).le,
    fun i => (hx i (mem_univ i)).trans (min_le_left _ _),
    fun i => (hx i (mem_univ i)).trans (min_le_right _ _),
    fun i => (le_max_left _ _).trans (hy i (mem_univ i)),
    fun i => (le_max_right _ _).trans (hy i (mem_univ i)),?_⟩
  intro i
  rw [mul_comm]
  exact (div_le_iff₀ (dy_pos _)).mp (hz i (mem_univ i))

omit [Nonempty ι] [Fintype ι] in
theorem row_ranges (hR : ∀ p ∈ K, ∀ q ∈ K, dist p q ≤ R) :
    (∀ p ∈ K, ∀ q ∈ K, |p.1-q.1| ≤ R) ∧ (∀ p ∈ K, ∀ q ∈ K, |p.2-q.2| ≤ R) := by
  simp only [Prod.dist_eq,Real.dist_eq,max_le_iff] at hR
  exact ⟨fun p h q h' => (hR p h q h').1,fun p h q h' => (hR p h q h').2⟩

theorem quot (ha : ∀ i, 0 < L.A i) (hb : ∀ i, 0 < L.B i)
    (hK : K.Nonempty) (hr : 0 ≤ R) (hR : ∀ p ∈ K, ∀ q ∈ K, dist p q ≤ R)
    (cur : L.continues K) (inK : L.closedUnder K) :
    ∃ d, transverse K d := by
  obtain ⟨_,_,_,hl,hu,_,hlA,_,huA,_,_⟩ := constants ha hb
  exact proj cur inK hlA hl huA hu hK hr (row_ranges hR).1

theorem unrestricted (ha : ∀ i, 0 < L.A i) (hb : ∀ i, 0 < L.B i)
    (hr : 0 ≤ R) (hR : ∀ p ∈ K, ∀ q ∈ K, dist p q ≤ R)
    (cur : L.continues K) (ht : transverse K d)
    {s : ℝ} (hs : 0 ≤ s)
    (hv : ∀ p : Law ι, score (p.avg L.A) (p.avg L.B) p.entropy d ≤ s) :
    upper K s := by
  obtain ⟨_,_,_,hl,hu,hj,_,hlB,huA,huB,hJ⟩ := constants ha hb
  exact variational_upper cur hlB hl (fun i => (ha i).le) huA huB hu (trans_cover ht)
    hr (row_ranges hR).2 hs ht.1 hj hJ hv

end Family

end PeakPressure
