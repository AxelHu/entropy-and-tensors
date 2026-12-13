import DigitTPP.Sets
import Mathlib.GroupTheory.Index
import Mathlib.Tactic.Group

/-! An injection refining the square-index bound; only two of the sets need colors. -/
namespace DigitTPP
variable {G I J K C D : Type*} [Group G] {x : I → G} {y : J → G} {z : K → G}

lemma meet (h : UniqueTriple x y z) (i i' : I) (j j' : J) (k k' a : K)
    (u : Commute (x i * (x i')⁻¹) (z a * (z k')⁻¹))
    (e : (x i)⁻¹ * (z a * (z k)⁻¹) * y j =
         (x i')⁻¹ * (z a * (z k')⁻¹) * y j') :
    i = i' ∧ j = j' ∧ k = k' := by
  have t : x i * (x i')⁻¹ * (y j' * (y j)⁻¹) * (z k * (z k')⁻¹) = 1 := by
    calc
      _ = (z a * (z k')⁻¹)⁻¹ *
            ((z a * (z k')⁻¹) * (x i * (x i')⁻¹)) *
              (y j' * (y j)⁻¹) * (z k * (z k')⁻¹) := by group
      _ = (z a * (z k')⁻¹)⁻¹ * x i *
            ((x i')⁻¹ * (z a * (z k')⁻¹) * y j') *
              (y j)⁻¹ * (z k * (z k')⁻¹) := by rw [← u.eq]; group
      _ = 1 := by rw [← e];group
  obtain ⟨r,s,v⟩ := h _ _ _ _ _ _ t
  exact ⟨r,s.symm,v⟩

lemma meet_pair (h : UniqueTriple x y z) (i i' : I) (j j' : J) (k a : K)
    (e : (x i)⁻¹ * (z a * (z k)⁻¹) * y j = (x i')⁻¹ * y j') :
    i = i' ∧ j = j' ∧ k = a :=
  meet h i i' j j' k a a (by simp) (by simpa using e)

lemma avoid_card [Finite C] (o : C) : Nat.card {c : C // c ≠ o} = Nat.card C - 1 := by
  classical
  letI := Fintype.ofFinite C
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
  exact (Fintype.card_subtype_compl (fun c : C => c = o)).trans (by simp)

end DigitTPP
