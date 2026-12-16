import ParabolicLayers.Gap
import ParabolicLayers.Average

/-! At resolution 4⁻ⁿ there are 8ⁿ disjoint conditional choices in the plane and 4ⁿ in the first coordinate. -/

noncomputable section
namespace ParabolicLayers
open Finset Metric MeasureTheory Filter Topology
open scoped Classical

variable {n : ℕ}

def mesh (n : ℕ) : ℝ := 1/(4:ℝ)^n

lemma mesh_pos (n : ℕ) : 0 < mesh n := by unfold mesh; positivity

abbrev Indices (n : ℕ) := Bits (n+n) × Bits n

def route (j : Bits (n+n)) (k : Bits n) (a : Indices n) : Word (n+n) :=
  zip a.1 j (Fin.append a.2 k)

lemma first_gap (j : Bits (n+n)) (k : Bits n) (a b : Indices n) (p : Plane)
    (h : a.1 ≠ b.1) :
    mesh n / 8 ≤ dist (act (route j k a) p).1 (act (route j k b) p).1 := by
  rw [route,route,act_zip,act_zip,Real.dist_eq]
  dsimp [bend]
  rw [add_sub_add_left_eq_sub]
  refine le_trans ?_ (X_fixed_gap h j)
  rw [mesh,pow_add,←pow_four]
  field_simp
  norm_num

lemma route_gap (j : Bits (n+n)) (k : Bits n) (a b : Indices n) (p : Plane)
    (h : a ≠ b) :
    mesh n / 8 ≤ dist (act (route j k a) p) (act (route j k b) p) := by
  rw [Prod.dist_eq]
  by_cases he : a.1 = b.1
  · apply le_max_of_le_right
    have hi : a.2 ≠ b.2 := fun eq => h (Prod.ext he eq)
    rw [route,route,act_zip,act_zip,he,Real.dist_eq,z_add,z_add]
    dsimp [bend]
    rw [add_sub_add_right_eq_sub,add_sub_add_left_eq_sub,add_sub_add_left_eq_sub]
    refine le_trans ?_ (Z_gap hi)
    rw [mesh]
    field_simp
    norm_num
  exact le_max_of_le_left (first_gap j k a b p he)

lemma disjoint_sum {ι E : Type*} [Fintype ι] [MetricSpace E] [MeasurableSpace E]
    [BorelSpace E] (f : ι → Plane → E) (hf : ∀ i, Continuous (f i)) (z : E)
    (h : ∀ i i' p, i ≠ i' → mesh n / 8 ≤ dist (f i p) (f i' p)) :
    ∑ i, μ.real (f i ⁻¹' ball z (mesh n/16)) ≤ 1 := by
  let S (i : ι) := f i ⁻¹' ball z (mesh n/16)
  have hd : (↑(univ : Finset ι) : Set ι).PairwiseDisjoint S := by
    intro i _ j _ he
    apply Set.disjoint_left.mpr
    intro p hp hq
    have hk : dist (f i p) z < mesh n / 16 := mem_ball.mp hp
    have hl : dist (f j p) z < mesh n / 16 := mem_ball.mp hq
    linarith [dist_triangle_right (f i p) (f j p) z,h i j p he]
  rw [←measureReal_biUnion_finset hd (fun i _ => (hf i).measurable measurableSet_ball)]
  exact measureReal_le_one

end ParabolicLayers
