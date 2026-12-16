import TriangleClouds.Coordinate
import TriangleClouds.Segments
import TriangleClouds.Ambient

noncomputable section
namespace TriangleClouds
open Finset Metric Filter Topology
open scoped Classical NNReal ENNReal

abbrev Index (n : ℕ) := Fin n → Bool

def row {n : ℕ} (i : Index n) := (List.ofFn i).map some

@[simp] lemma row_length {n : ℕ} (i : Index n) : (row i).length = n := by simp [row]

lemma row_flags {n : ℕ} (i : Index n) : (row i).map (flag 0) = List.ofFn i := by
  have h : flag 0 ∘ some = id := by funext b; simp [flag]
  rw [row,List.map_map,h,List.map_id_fun,id_eq]

lemma row_vertical (t : ℝ) (w : List Bool) : word t (w.map some) 0 1 = 0 := by
  induction w with
  | nil => rfl
  | cons i w ih =>
    cases i <;> simp [F,digit,ih]

def axis {n : ℕ} (p : ℝ) (i : Index n) := word p⁻¹ (row i) 0 0

variable {p : ℝ} (hp : Root p) {K : Set Space} {n : ℕ}
include hp

lemma axis_le (i : Index n) : |axis p i| ≤ 1 := by
  simpa [axis] using (coord_le (word p⁻¹ (row i) 0) 0 0).trans
    (word_in_ball hp.invpos hp.small _)

lemma axis_sep {i j : Index n} (h : i ≠ j) :
    sep p * (2:ℝ)⁻¹ ^ n ≤ |axis p i - axis p j| := by
  have hd : (row i).map (flag 0) ≠ (row j).map (flag 0) := by
    rw [row_flags,row_flags]
    exact fun he => h (List.ofFn_injective he)
  simpa only [axis,row_length] using coordinates_separated hp 0 (by simp) hd

lemma axis_point (hf : Fixed (F p⁻¹) K) (hz : 0 ∈ K)
    (i : Index n) {z : ℝ} (hn : 0 ≤ z) (hb : z ≤ (p⁻¹)^n) :
    !₂[axis p i,z] ∈ K := by
  have ht := pow_pos hp.invpos n
  have hy := vertical hp.invpos hp.large.le hp.lt hf hz
    ⟨div_nonneg hn ht.le, (div_le_one ht).mpr hb⟩
  have he : word p⁻¹ (row i) ((z/(p⁻¹)^n) • north) = !₂[axis p i,z] := by
    rw [translate,row_length,smul_smul,mul_div_cancel₀ _ ht.ne']
    ext j
    fin_cases j
    · simp [north,axis]
    · have e : word p⁻¹ (row i) 0 1 = 0 := row_vertical _ _
      simp [north,e]
  exact he ▸ hf.word_in (row i) hy

end TriangleClouds
