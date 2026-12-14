import FourCopies.Trace
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Finset.Powerset

/-!
Counting by principal right ideals. Equal counts in principal
downsets imply equal counts of generators, without any hypothesis
on generators of nonprincipal ideals.
-/
namespace FourCopies

open Finset

theorem generators {X : Type*} [DecidableEq X] (f : X → Finset X)
    (s t : Finset X) (h : ∀ x, (s.filter (fun z => f z ⊆ f x)).card =
       (t.filter (fun z => f z ⊆ f x)).card) (I : Finset X) :
    (s.filter (fun z => f z = I)).card = (t.filter (fun z => f z = I)).card := by
  have totals (p : Finset X) (w : Finset X) :
      ∑ j ∈ p.powerset, (w.filter (fun z => f z = j)).card =
        (w.filter (fun z => f z ⊆ p)).card := by
    have e := sum_fiberwise_eq_sum_filter w p.powerset f (fun _ => (1:ℕ))
    simpa only [sum_const,nsmul_eq_mul,mul_one,Nat.cast_id,mem_powerset] using e
  induction I using Finset.strongInductionOn with
  | _ I ih =>
    by_cases gen : ∃ x, f x = I
    · obtain ⟨x,rfl⟩ := gen
      have e := ((totals (f x) s).trans (h x)).trans (totals (f x) t).symm
      have mem : f x ∈ (f x).powerset := mem_powerset.mpr (Subset.refl _)
      rw [← sum_erase_add _ _ mem,← sum_erase_add (f x).powerset
          (fun j => (t.filter (fun z => f z = j)).card) mem] at e
      have eq : ∑ j ∈ (f x).powerset.erase (f x), (s.filter (fun z => f z = j)).card =
                ∑ j ∈ (f x).powerset.erase (f x), (t.filter (fun z => f z = j)).card := by
        refine sum_congr rfl ?_
        intro j hj
        obtain ⟨ne,hj⟩ := mem_erase.mp hj
        exact ih j (Finset.ssubset_iff_subset_ne.mpr ⟨mem_powerset.mp hj,ne⟩)
      rw [eq] at e
      exact Nat.add_left_cancel e
    · push Not at gen
      simp [gen]

end FourCopies
