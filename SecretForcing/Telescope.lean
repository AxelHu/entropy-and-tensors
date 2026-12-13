import SecretForcing.Rank
import Mathlib.Data.Finset.Card

/-!
# Charging fresh helpers against a qualified block

One unit is deducted whenever a subset of the block first recovers
the secret with the new helper. Different subsets may be used at
different steps.
-/
namespace SecretForcing.Rank
variable {α : Type*} (r : Rank α) {V T P E D : Set α}

lemma cut (q : r.c D V = 0) (sub : T ⊆ V)
    (hide : r.c D (T ∪ P) = 1) (read : r.c D (E ∪ (T ∪ P)) = 0) :
    r.c V (E ∪ P) + 1 ≤ r.c V P := by
  have a := r.anti E (show P ⊆ T ∪ P by tauto_set)
  have b := r.anti E (show D ∪ (T ∪ P) ⊆ D ∪ (V ∪ P) by tauto_set)
  have c := r.recover D (show V ⊆ V ∪ P by tauto_set) q
  linarith only [r.swap E V P,r.swap E D (T ∪ P),r.add_cost D E (V ∪ P),
    a,b,c,hide,read]

lemma telescope (z : r.h D = 1) (q : r.c D V = 0) (P : Set α) (H : Finset α)
    (hit : ∀ i ∈ H, ∃ T ⊆ V,
      r.c D (T ∪ (↑H \ {i} ∪ P)) = 1 ∧ r.c D ({i} ∪ T) = 0) :
    r.c V (↑H ∪ P) + H.card ≤ r.c V P := by
  classical
  induction H using Finset.induction_on with
  | empty => simp
  | @insert i H hi ih =>
    obtain ⟨T,sub,hide,read⟩ := hit i (by simp)
    have h : (↑(insert i H) : Set α) \ {i} = ↑H := by
      ext j
      simp only [Finset.mem_coe,Finset.mem_insert,Set.mem_diff,Set.mem_singleton_iff]
      grind
    rw [h] at hide
    have c := r.cut q sub hide (r.recover D
      (show {i} ∪ T ⊆ {i} ∪ (T ∪ (↑H ∪ P)) by tauto_set) read)
    have b : ∀ j ∈ H, ∃ T ⊆ V,
        r.c D (T ∪ (↑H \ {j} ∪ P)) = 1 ∧ r.c D ({j} ∪ T) = 0 := by
      intro j hj
      obtain ⟨U,su,u,v⟩ := hit j (by simp [hj])
      have w := r.anti D (show U ∪ ((↑H : Set α) \ {j} ∪ P) ⊆
          U ∪ ((↑(insert i H) : Set α) \ {j} ∪ P) by
        rw [Finset.coe_insert]
        intro x hx
        exact hx.imp_right fun hp => hp.imp_left fun h => ⟨Set.mem_insert_of_mem _ h.1,h.2⟩)
      exact ⟨U,su,le_antisymm ((r.bound _ _).trans z.le) (u.ge.trans w),v⟩
    rw [Finset.coe_insert,Finset.card_insert_of_notMem hi,
        show (insert i (↑H : Set α)) ∪ P = {i} ∪ (↑H ∪ P) by ext; simp [or_assoc]]
    push_cast
    linarith only [c,ih b]

lemma subadd (S T : Set α) : r.h (S ∪ T) ≤ r.h S + r.h T := by
  have e := r.bound S T
  unfold c at e
  linarith

end SecretForcing.Rank
