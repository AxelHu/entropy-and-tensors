import GuardedDuality.Closure

/-!
# Separation with a single cap, on a single finite set

The positive hypotheses are checklists for one realized scheme:
access after contracting all padding helpers, the access transitions
charging each filler, and the guarded tests in the sheet. Competing
ranks need only the same access (or its dual), and a single indicated
linear inequality on a specified minor.
-/
namespace GuardedDuality
open SecretForcing
open scoped Classical
noncomputable section

variable {α : Type*} {r s : Rank α} {d : α}

def opposite (r : Rank α) (d : α) (S : Set α) :=
  if d ∈ S then (0 : ℝ) else 1 - r.c {d} ({d} ∪ S)ᶜ

lemma trivial_read (r : Rank α) {S : Set α} (hd : d ∈ S) : r.c {d} S = 0 := by
  rw [Rank.c,Set.union_eq_self_of_subset_left (Set.singleton_subset_iff.mpr hd),sub_self]

variable [Fintype α]

theorem opposite_same (whole : r.c {d} {d}ᶜ = 0)
    (opp : ∀ S, s.c {d} S = opposite r d S) : Same r (Dual.rank s) {d} := by
  have one : s.h {d} = 1 := by
    simpa [opposite,whole] using opp ∅
  intro S
  by_cases h : d ∈ S
  · rw [trivial_read _ h,trivial_read _ h]
  rw [Dual.access s d S h,one,opp,opposite,if_neg (by simp),
    show ({d} ∪ ({d} ∪ S)ᶜ)ᶜ = S by ext x; simp; grind]
  ring

theorem strict_gaps {g : Sheet α} {o E : Set α} {C H q : ℝ} {f : Point → α}
    (whole : r.c {d} {d}ᶜ = 0)
    (inj : Function.Injective f) (hd : Disjoint (slots f Finset.univ) E)
    (plan : g.Plan o f (target q) H 128) (amplified : g.Amplifies r {d} E C)
    (hq : 1 < q) (hQ : q ≤ 128) :
    Gap C {d} (r.c {d}) ingleton E f ∧
    Gap C {d} (opposite r d) mmrv (E ∪ slots f Finset.univ)ᶜ f := by
  constructor
  · apply margin ing_continuous
    intro s same all
    have a := amplified.fits (s := s) (fun S => (same S).symm) all
    exact hom_gap (plan.spec a) hq hQ
  · apply margin mmrv_continuous
    intro s opp all
    have a := amplified.fits (opposite_same whole opp)
      (fun i => (Dual.single_le s i).trans (all i))
    exact dual_gap inj hd (plan.spec a) hq hQ

end
end GuardedDuality
