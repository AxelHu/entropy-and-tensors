import SlopeClouds.Rows

noncomputable section
namespace SlopeClouds
open Finset Metric Filter Topology
open scoped Classical NNReal ENNReal

def sheet (p : ℕ) := ⋃ j ∈ range (divisions p), ⋃ i ∈ range (rows p), graph p j i '' C
def K : Set Plane := insert 0 (⋃ p : ℕ, sheet (p+1))

lemma sheet_compact (p : ℕ) : IsCompact (sheet p) := by
  unfold sheet
  apply Set.Finite.isCompact_biUnion (finite_toSet _)
  intro j _
  apply Set.Finite.isCompact_biUnion (finite_toSet _)
  intro i _
  exact C_compact.image (graph_continuous p j i)

lemma sheet_mem {p : ℕ} {x : Plane} :
    x ∈ sheet p ↔ ∃ j < divisions p, ∃ i < rows p, ∃ t ∈ C, x = graph p j i t := by
  simp [sheet,eq_comm]

lemma K_mem {x : Plane} :
    x ∈ K ↔ x = 0 ∨ ∃ p : ℕ, 0 < p ∧ x ∈ sheet p := by
  simp only [K,Set.mem_insert_iff,Set.mem_iUnion]
  refine or_congr_right ⟨fun ⟨p,hp⟩ => ⟨p+1,Nat.succ_pos _,hp⟩,?_⟩
  rintro ⟨_|p,hp,h⟩
  · omega
  · exact ⟨p,h⟩

lemma graph_mem {p j i : ℕ} (hp : 0 < p) (hj : j < divisions p)
    (hi : i < rows p) {t : ℝ} (ht : t ∈ C) : graph p j i t ∈ K :=
  K_mem.mpr (Or.inr ⟨p,hp,sheet_mem.mpr ⟨j,hj,i,hi,t,ht,rfl⟩⟩)

lemma K_zero : (0:Plane) ∈ K := K_mem.mpr (.inl rfl)

lemma K_C {x : Plane} (hx : x ∈ K) : x 1 ∈ C := by
  rcases K_mem.mp hx with rfl|⟨p,hp,hs⟩
  · exact C_zero
  obtain ⟨j,hj,i,hi,t,ht,rfl⟩ := sheet_mem.mp hs
  exact ordinate_C hp hj hi ht

lemma sheet_bounds {x : Plane} {p : ℕ} (hx : x ∈ sheet p) :
    |x 0| ≤ q p ∧ 3*q p ≤ x 1 ∧ x 1 ≤ 4*q p := by
  obtain ⟨j,hj,i,hi,t,ht,rfl⟩ := sheet_mem.mp hx
  exact ⟨(height_bound hj hi ht).trans (q_anti (by omega)),ordinate_bounds _ _ _ ht⟩

lemma sheet_ball {x : Plane} {p : ℕ} (hx : x ∈ sheet p) : dist x 0 ≤ 5*q p := by
  obtain ⟨h₁,h₂,h₃⟩ := sheet_bounds hx
  have hq := q_pos p
  rw [← sq_le_sq₀ dist_nonneg (by positivity),dist_eq_norm,sub_zero,
    EuclideanSpace.real_norm_sq_eq,Fin.sum_univ_two]
  have he := pow_le_pow_left₀ (abs_nonneg _) h₁ 2
  rw [sq_abs] at he
  nlinarith [pow_le_pow_left₀ (show 0 ≤ x 1 by linarith) h₃ 2]

lemma K_compact : IsCompact K := by
  rw [isCompact_iff_finite_subcover]
  intro ι U ho hU
  obtain ⟨i,hi⟩ := Set.mem_iUnion.mp (hU K_zero)
  obtain ⟨ε,hε,hball⟩ := Metric.isOpen_iff.mp (ho i) 0 hi
  obtain ⟨n,hn⟩ := q_small (by linarith : 0 < ε/5)
  let T := ⋃ p ∈ range n, sheet (p+1)
  have hT : IsCompact T := Set.Finite.isCompact_biUnion (finite_toSet _) (fun _ _ => sheet_compact _)
  have hTK : T ⊆ K := by
    intro x hx
    obtain ⟨p,h⟩ := Set.mem_iUnion.mp hx
    exact K_mem.mpr (.inr ⟨p+1,Nat.succ_pos _,(Set.mem_iUnion.mp h).choose_spec⟩)
  obtain ⟨f,hf⟩ := isCompact_iff_finite_subcover.mp hT U ho (hTK.trans hU)
  refine ⟨insert i f,fun x hx => ?_⟩
  by_cases h : x ∈ T
  · obtain ⟨j,hj⟩ := Set.mem_iUnion.mp (hf h)
    obtain ⟨hmem,hu⟩ := Set.mem_iUnion.mp hj
    exact Set.mem_iUnion.mpr ⟨j,Set.mem_iUnion.mpr ⟨mem_insert_of_mem hmem,hu⟩⟩
  refine Set.mem_iUnion.mpr ⟨i,Set.mem_iUnion.mpr ⟨mem_insert_self _ _,?_⟩⟩
  rcases Set.mem_insert_iff.mp hx with rfl|hu
  · exact hi
  obtain ⟨p,hp⟩ := Set.mem_iUnion.mp hu
  have hn' : n ≤ p := le_of_not_gt fun hlt =>
    h (Set.mem_iUnion.mpr ⟨p,Set.mem_iUnion.mpr ⟨mem_range.mpr hlt,hp⟩⟩)
  exact hball (mem_ball.mpr (by linarith [q_anti (Nat.le_succ_of_le hn'),sheet_ball hp]))

end SlopeClouds
