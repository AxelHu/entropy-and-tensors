import SecretForcing.Forced

/-! # Accumulating local error on the eight observers -/
namespace SecretForcing.Thirty
open RankGap RankGap.Point Label Form
noncomputable section

lemma collect_neutral (U : Finset Point) : Neutral (collect U) := by
  intro l hl
  simp only [collect,Set.mem_iUnion] at hl
  obtain ⟨i,hi,h⟩ := hl
  unfold packet at h
  split at h
  · exact ((plain_neutral _).add (plain_neutral _)) l h
  · exact (plain_neutral _) l h

lemma collect_insert (i : Point) (U : Finset Point) :
    collect (insert i U) = packet i ∪ collect U := by
  ext l
  simp [collect]

def size (U : Finset Point) : ℕ := U.card + if H ∈ U then 1 else 0

variable {r : Rank Label} {δ : ℝ}

lemma insert_form (a : Fit r δ) {S : Set Label} {n : ℕ}
    (hs : Neutral S) (f : Form)
    (h : original.h S - 2 * n * δ ≤ r.h S ∧ r.h S ≤ original.h S + 8 * n * δ) :
    original.h (Y f ∪ S) - 2 * ↑(n+1) * δ ≤ r.h (Y f ∪ S) ∧
    r.h (Y f ∪ S) ≤ original.h (Y f ∪ S) + 8 * ↑(n+1) * δ := by
  have hc := comparison a hs f
  unfold Rank.c at hc
  push_cast
  constructor <;> linarith

theorem joint (a : Fit r δ) (U : Finset Point) :
    h4 U - 2 * size U * δ ≤ projected r U ∧ projected r U ≤ h4 U + 8 * size U * δ := by
  rw [← original_projection]
  unfold projected
  induction U using Finset.induction_on with
  | empty => simp [collect,size,original.empty,r.empty]
  | @insert i U hi ih =>
    rw [collect_insert, packet]
    by_cases he : i = H
    · subst i
      have e : size (insert H U) = size U + 1 + 1 := by
        simp [size,hi,Finset.card_insert_of_notMem]
      rw [if_pos rfl, Set.union_assoc,e]
      exact insert_form a ((plain_neutral _).add (collect_neutral U)) _
        (insert_form a (collect_neutral U) _ ih)
    · have e : size (insert i U) = size U + 1 := by
        simp [size,hi,Ne.symm he,Finset.card_insert_of_notMem]
        omega
      rw [if_neg he,e]
      exact insert_form a (collect_neutral U) _ ih

end
end SecretForcing.Thirty
