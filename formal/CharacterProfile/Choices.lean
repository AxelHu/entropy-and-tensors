import PriceDigits.Optimal
import Mathlib.Data.Fintype.BigOperators

/-! A lower construction with prescribed numbers of positions of each colour. -/
noncomputable section
namespace CharacterProfile
open MatchTPP PriceDigits Finset
variable {J W : Type*} [AddCommGroup W] [Fintype J] [DecidableEq J]

abbrev Choice (n a : J → ℕ) := (j : J) → sets (Fin (n j)) (a j)

lemma choices (n a : J → ℕ) :
    Fintype.card (Choice n a) = ∏ j, (n j).choose (a j) := by
  simp only [Choice,Fintype.card_pi,set_size,Fintype.card_fin]

variable {n a : J → ℕ}

def pick (S : Choice n a) (t : (j : J) × Fin (n j)) : ℕ :=
    if t.2 ∈ (S t.1).val then 1 else 0

def showAt (g : J → W) (T : Choice n a) (t : (j : J) × Fin (n j)) : W :=
    if t.2 ∈ (T t.1).val then g t.1 else 0

omit [DecidableEq J] in
lemma diff (g : J → W) (S T : Choice n a) :
    dotN _ W (pick T) (showAt g T) - dotN _ W (pick S) (showAt g T) =
    ∑ j, ((T j).val \ (S j).val).card • g j := by
  rw [eval,eval,Fintype.sum_sigma,Fintype.sum_sigma,← sum_sub_distrib]
  refine sum_congr rfl fun j _ => ?_
  rw [← sum_sub_distrib,← sum_const]
  have tr : (T j).val \ (S j).val =
      univ.filter (fun t => t ∈ (T j).val ∧ t ∉ (S j).val) := by ext; simp
  rw [tr,sum_filter]
  apply sum_congr rfl
  intro t _
  by_cases a : t ∈ (T j).val <;> by_cases b : t ∈ (S j).val <;>
    simp [pick,showAt,a,b]

omit [DecidableEq J] in
theorem selected (g : J → W) (free : zeroFree g a) (n : J → ℕ) :
    Matching (dotN _ W) (pick (n:=n) (a:=a)) (showAt g) := by
  intro S T
  refine ⟨fun e => ?_,by rintro rfl;rfl⟩
  have card (X : Choice n a) (j : J) : (X j).val.card = a j :=
    (mem_powersetCard.mp (X j).property).2
  have le (j : J) : ((T j).val \ (S j).val).card ≤ a j :=
    (card_le_card sdiff_subset).trans_eq (card T j)
  have z := free _ le ((diff g S T).symm.trans (sub_eq_zero.mpr e.symm))
  funext j
  exact Subtype.ext (eq_of_subset_of_card_le
    (sdiff_eq_empty_iff_subset.mp (card_eq_zero.mp (z j)))
    ((card S j).trans (card T j).symm).le).symm

end CharacterProfile
