import RankGap.Cone

/-! # Removing all private directions preserves field representability

The generic rank-profile identity also gives the balanced version of our inequality.
-/
namespace RankGap
noncomputable section
open Finset
variable {ι : Type*} [DecidableEq ι] [Fintype ι]

/-- Entropy (or rank) contributed by one coordinate beyond all the others. -/
def excess (h : Finset ι → ℝ) (i : ι) : ℝ :=
  h univ - h (univ.erase i)

/-- Indicator of membership of i, as a modular set function. -/
def atom (i : ι) (U : Finset ι) : ℝ := if i ∈ U then 1 else 0

def trim (h : Finset ι → ℝ) (S : Finset ι) : Finset ι → ℝ :=
  h - ∑ i ∈ S, excess h i • atom i

lemma trim_excess (h : Finset ι → ℝ) {i : ι} {S : Finset ι} (hi : i ∉ S) :
    excess (trim h S) i = excess h i := by
  have heq : (∑ j ∈ S, excess h j • atom j) univ =
      (∑ j ∈ S, excess h j • atom j) (univ.erase i) := by
    rw [sum_apply, sum_apply]
    apply sum_congr rfl
    intro j hj
    have hji : j ≠ i := by rintro rfl; contradiction
    simp [atom, hji]
  simp only [excess, trim, Pi.sub_apply] at heq ⊢
  linarith only [heq]

variable {K V : Type*} [DivisionRing K] [AddCommGroup V] [Module K V]
variable [FiniteDimensional K V]
local notation "S" => Submodule K V

def dims (X : ι → S) (U : Finset ι) : ℝ := r (U.sup X)

private lemma remove_one (X : ι → S) (i : ι) :
    ∃ Y : ι → S, dims Y = dims X - excess (dims X) i • atom i := by
  let R := (univ.erase i).sup X
  let Y (j : ι) := if j = i then X i ⊓ R else X j
  have hsame (T : Finset ι) (ht : i ∉ T) : T.sup Y = T.sup X :=
    sup_congr rfl fun j hj => if_neg (by rintro rfl; contradiction)
  have hall : univ.sup X = X i ⊔ R :=
    calc
      _ = (insert i (univ.erase i)).sup X := by rw [insert_erase (mem_univ i)]
      _ = _ := sup_insert
  use Y
  funext T
  by_cases hi : i ∈ T
  · let Q := (T.erase i).sup X
    have hqr : Q ≤ R := sup_mono (by
      intro j hj; exact mem_erase.mpr ⟨(mem_erase.mp hj).1, mem_univ j⟩)
    have hx : T.sup X = X i ⊔ Q :=
      calc
        _ = (insert i (T.erase i)).sup X := by rw [insert_erase hi]
        _ = _ := sup_insert
    have hy : T.sup Y = (X i ⊓ R) ⊔ Q :=
      calc
        _ = (insert i (T.erase i)).sup Y := by rw [insert_erase hi]
        _ = _ := by rw [sup_insert, hsame _ (notMem_erase i T)]; simp [Y,Q]
    have hu : (X i ⊓ R) ⊓ Q = X i ⊓ Q := by rw [inf_assoc, inf_eq_right.mpr hqr]
    have h := modlaw (X i ⊓ R) Q
    rw [hu] at h
    simp only [Pi.sub_apply, Pi.smul_apply, atom, if_pos hi, smul_eq_mul,
      mul_one, excess, dims, hy, hx, hall]
    change _ = _ - (r (X i ⊔ R) - r R)
    linarith only [h, modlaw (X i) R, modlaw (X i) Q]
  · simp [dims, atom, hi, hsame T hi]

lemma trim_dims (X : ι → S) (U : Finset ι) :
    ∃ Y : ι → S, dims Y = trim (dims X) U := by
  induction U using Finset.induction_on with
  | empty => exact ⟨X, by simp [trim]⟩
  | @insert i T hi ih =>
    obtain ⟨Y,hY⟩ := ih
    obtain ⟨Z,hZ⟩ := remove_one Y i
    refine ⟨Z, ?_⟩
    rw [hZ,hY,trim_excess _ hi]
    unfold trim
    rw [sum_insert hi]
    abel

/-- Test the profile after balancing, as in the quantum linear rank cone. -/
def balancedGap (h : Profile) := gap (trim h univ)

theorem balanced_field_nonneg (X : Point → S) :
    0 ≤ balancedGap (profile X) := by
  obtain ⟨Y,hY⟩ := trim_dims X univ
  change 0 ≤ gap (trim (dims X) univ)
  rw [← hY]
  exact field_nonneg Y


lemma trim_atom (i : ι) : trim (atom i) univ = 0 := by
  have e (j : ι) : excess (atom i) j = if j = i then 1 else 0 := by
    by_cases h : j = i
    · subst i; simp [excess, atom]
    · simp [excess, atom, h, Ne.symm h]
  unfold trim
  simp [e, ite_smul]

theorem balanced_atom (i : Point) : balancedGap (atom i) = 0 := by
  simp [balancedGap, trim_atom, gap]

theorem balanced_gap_eq (h : Profile) :
    balancedGap h = gap h - ∑ i, excess h i * gap (atom i) := by
  have e (s : Finset Point) :
      gap (∑ i ∈ s, excess h i • atom i) = ∑ i ∈ s, excess h i * gap (atom i) := by
    induction s using Finset.induction_on with
    | empty => simp [gap]
    | @insert i t hi ih => rw [sum_insert hi,sum_insert hi,gap_add,gap_smul,ih]
  rw [balancedGap, trim, sub_eq_add_neg, gap_add, ← neg_one_smul ℝ,
    gap_smul, e, neg_one_mul, sub_eq_add_neg]

theorem balanced_witness_gap : balancedGap h4 = -1 := by
  have h (i : Point) : excess h4 i = 0 := sub_eq_zero.mpr (redundant i)
  simp [balanced_gap_eq, h, witness_gap]


end
end RankGap
