import GuardedDuality.Blueprint

/-! # Attainment of the exact Shannon bound

For a complementary pair of unit roles, the account which enforces
their caps also rules out a smaller global maximum. No entropic
inequality beyond polymatroidality is used.
-/
namespace GuardedDuality
open SecretForcing
variable {α : Type*} {r s : Rank α} {D E : Set α} {x y : α} {C : ℝ}

theorem Invoice.tight (a : Invoice r D E x y C 1) (privateY : r.c D ({y} ∪ E) = 1)
    (same : Same r s D) : ∃ i, C ≤ s.h {i} := by
  by_contra! all
  let T := ({y} : Set α) ∪ {x}
  let V := T ∪ a.selectors
  have pair : s.c D T = 0 := (same _).symm.trans a.pair
  have q : s.c D V = 0 := s.recover D Set.subset_union_left pair
  have v := (a.bill.move same).bill q
  have w := s.unit ((same _).symm.trans a.privateX) (s.recover D
    (show T ⊆ {y} ∪ ({x} ∪ E) by unfold T; tauto_set) pair)
  have u := s.unit ((same _).symm.trans privateY) (s.recover D
    (show T ⊆ {x} ∪ ({y} ∪ E) by unfold T; tauto_set) pair)
  have z := (s.left (show T ⊆ V from Set.subset_union_left) E).trans
    (s.anti V a.sub)
  have j : s.c T E = s.c {x} E + s.c {y} ({x} ∪ E) := by
    unfold T
    rw [Set.union_comm, s.chain]
  have t : s.h T < C + C := (s.subadd _ _).trans_lt (add_lt_add (all y) (all x))
  linarith only [w,u.trans (s.anti {x} (show E ⊆ {y} ∪ E by tauto_set)),
    z,j,t,v,s.subadd T (↑a.selectors),union_cap (fun i => (all i).le) a.selectors,a.amount]

end GuardedDuality
