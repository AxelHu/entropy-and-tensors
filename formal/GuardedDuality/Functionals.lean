import Mathlib.Tactic.DeriveFintype
import GuardedDuality.Profile
import GuardedDuality.Dual
import Mathlib.Tactic.Ring

/-! # Two balanced functionals on five observations -/
namespace GuardedDuality
open SecretForcing
inductive Point
  | a | b | c | d | e
  deriving Fintype, DecidableEq

open Point
abbrev Profile := Finset Point → ℝ

noncomputable def mmrv (h : Profile) : ℝ :=
    3 * h {b,c}
    + 2 * h {a,c}
    + 2 * h {a,b}
    + h {b,d}
    + h {c,d}
    + h {b,e}
    + h {c,e}
    - h {a}
    - h {b,c,d}
    - h {b,c,e}
    - h {d,e}
    - 2 * h {c}
    - 2 * h {b}
    - 3 * h {a,b,c}

noncomputable def backward (h : Profile) : ℝ :=
    3 * h {a,d,e}
    + 2 * h {b,d,e}
    + 2 * h {c,d,e}
    + h {a,c,e}
    + h {a,b,e}
    + h {a,c,d}
    + h {a,b,d}
    - h {b,c,d,e}
    - h {a,e}
    - h {a,d}
    - h {a,b,c}
    - 2 * h {a,b,d,e}
    - 2 * h {a,c,d,e}
    - 3 * h {d,e}

noncomputable def ingleton (h : Profile) : ℝ :=
    h {b,d}
    + h {b,e}
    + h {c,d}
    + h {c,e}
    + h {d,e}
    - h {b,d,e}
    - h {c,d,e}
    - h {b,c}
    - h {d}
    - h {e}

noncomputable section

def flip (h : Profile) (b : Point → ℝ) : Profile :=
  fun S => h (Finset.univ \ S) - h Finset.univ + ∑ i ∈ S, b i

lemma reversed (h : Profile) (w : Point → ℝ) : mmrv (flip h w) = backward h := by
  unfold mmrv backward flip
  rw [show (Finset.univ \ {b,c} : Finset Point) = {a,d,e} by decide,
    show (Finset.univ \ {a,c} : Finset Point) = {b,d,e} by decide,
    show (Finset.univ \ {a,b} : Finset Point) = {c,d,e} by decide,
    show (Finset.univ \ {b,d} : Finset Point) = {a,c,e} by decide,
    show (Finset.univ \ {c,d} : Finset Point) = {a,b,e} by decide,
    show (Finset.univ \ {b,e} : Finset Point) = {a,c,d} by decide,
    show (Finset.univ \ {c,e} : Finset Point) = {a,b,d} by decide,
    show (Finset.univ \ {a} : Finset Point) = {b,c,d,e} by decide,
    show (Finset.univ \ {b,c,d} : Finset Point) = {a,e} by decide,
    show (Finset.univ \ {b,c,e} : Finset Point) = {a,d} by decide,
    show (Finset.univ \ {d,e} : Finset Point) = {a,b,c} by decide,
    show (Finset.univ \ {c} : Finset Point) = {a,b,d,e} by decide,
    show (Finset.univ \ {b} : Finset Point) = {a,c,d,e} by decide,
    show (Finset.univ \ {a,b,c} : Finset Point) = {d,e} by decide]
  simp [Finset.sum_insert]
  ring

variable {α : Type*} [Fintype α] (r : Rank α) (f : Point → α)

def profile (r : Rank α) (f : Point → α) : Profile := fun S => r.h (slots f S)

lemma price_slots (inj : Function.Injective f) (S : Finset Point) :
    Dual.price r (slots f S) = ∑ i ∈ S, r.h {f i} := by
  induction S using Finset.induction_on with
  | empty => simp [slots]
  | @insert i S hi ih =>
    have p : Disjoint ({f i} : Set α) (slots f S) := by
      simp [slots,inj.eq_iff,hi]
    rw [slots_insert,Dual.join r p,Dual.single,Finset.sum_insert hi,ih]

omit [Fintype α] in
lemma slot_diff (inj : Function.Injective f) (S : Finset Point) :
    slots f (Finset.univ \ S) = slots f Finset.univ \ slots f S := by
  apply Set.ext
  intro x
  simp only [slots,Finset.coe_sdiff,Finset.coe_univ]
  exact Set.ext_iff.mp (Set.image_diff inj _ _) x

theorem dual_test (inj : Function.Injective f) (E : Set α)
    (hd : Disjoint (slots f Finset.univ) E) :
    mmrv (profile (r.contract (E ∪ slots f Finset.univ)ᶜ) f) =
      backward (profile ((Dual.rank r).contract E) f) := by
  rw [← reversed _ (fun i => r.h {f i})]
  congr 1
  funext S
  have a : slots f S ⊆ slots f Finset.univ :=
    Set.image_mono (by simp)
  change r.c (slots f S) _ = (Dual.rank r).c (slots f (Finset.univ \ S)) E -
    (Dual.rank r).c (slots f Finset.univ) E + ∑ i ∈ S, r.h {f i}
  rw [Dual.minor r hd a, price_slots r f inj, slot_diff f inj]

end
end GuardedDuality
