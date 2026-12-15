import FixedSlices.Product

/-! A bounded coloring separates all distinct grid cells of one color. -/
noncomputable section
namespace FixedSlices
open SimilarityDimension Module Filter Topology Finset
open scoped Classical
open PadicOverlap PadicOverlap.Law DiagonalOverlap DiagonalDimension
universe u
variable {A B C : Type u} [Fintype A] [Fintype B] [Fintype C]
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E]

def residue (n : ℕ) (x : ℤ) : Fin (n+1) :=
  ⟨(x % (n+1:ℤ)).toNat,by
    have h := Int.emod_lt_of_pos x (by omega : 0 < (n+1:ℤ))
    omega⟩

lemma residue_eq (n : ℕ) (x y : ℤ) (h : residue n x = residue n y)
    (e : (y:ℝ) - x < n+1) : y ≤ x := by
  have ht : x ≡ y [ZMOD (n+1:ℤ)] := by
    have he := congrArg Fin.val h
    simp only [residue] at he
    have h₁ := Int.emod_nonneg x (by omega : (n+1:ℤ) ≠ 0)
    have h₂ := Int.emod_nonneg y (by omega : (n+1:ℤ) ≠ 0)
    change x % (n+1:ℤ) = y % (n+1:ℤ)
    omega
  by_contra! hh
  have he := Int.le_of_dvd (sub_pos.mpr hh) (Int.modEq_iff_dvd.mp ht)
  have h' : (n:ℝ)+1 ≤ (y:ℝ) - x := by exact_mod_cast he
  exact e.not_ge h'

abbrev Hue (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] (n : ℕ) :=
  Axes E → Fin (n+1)

def color (n : ℕ) (x : E) : Hue E n := fun i => residue n (bucket x i)

lemma color_far {n : ℕ} {x y : E} (h : color n x = color n y)
    (e : bucket x ≠ bucket y) : (n:ℝ) < ‖x-y‖ := by
  by_contra! hh
  apply e
  ext i
  have hb := (coord_bound (x-y) i).trans hh
  rw [coord_sub,abs_le] at hb
  have he : residue n ⌊coord x i⌋ = residue n ⌊coord y i⌋ := congrFun h i
  change ⌊coord x i⌋ = ⌊coord y i⌋
  apply le_antisymm
  · apply residue_eq n _ _ he.symm
    linarith [Int.floor_le (coord x i),Int.lt_floor_add_one (coord y i)]
  · apply residue_eq n _ _ he
    linarith [Int.floor_le (coord y i),Int.lt_floor_add_one (coord x i)]

def gap (D : SIFS A E) := 2*D.radius + finrank ℝ E + 2

omit [FiniteDimensional ℝ E] in
lemma gap_gt (D : SIFS A E) : 2*(D.radius:ℝ) + finrank ℝ E + 1 < gap D := by
  unfold gap
  push_cast
  linarith

end FixedSlices
