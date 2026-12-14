import GuardedDuality.Functionals

/-!
# Entropic and normal-quotient restrictions

MMRV: Csirmaz's appendix proof. A gluing with unchanged ABC and BCDE
marginals and conditional independence of A and DE given BC suffices.
Ingleton: a common-information extension suffices. We allow dependent
coordinates and arbitrary groups of observations as the common part.
-/

namespace GuardedDuality
open SecretForcing Point

def Submod (t : Profile) := ∀ A B, t (A ∪ B) + t (A ∩ B) ≤ t A + t B

def Glued (h : Profile) := ∃ t : Profile, Submod t ∧
  (∀ S, S ⊆ {a,b,c} ∨ S ⊆ {b,c,d,e} → h S = t S) ∧
  t {a,b,c} + t {b,c,d,e} = t {b,c} + t {a,b,c,d,e}

set_option maxHeartbeats 1200000 in
theorem Glued.nonnegative {h : Profile} (g : Glued h) : 0 ≤ mmrv h := by
  obtain ⟨t,sub,agree,indep⟩ := g
  unfold mmrv
  rw [agree {b,c} (by decide),
    agree {a,c} (by decide),
    agree {a,b} (by decide),
    agree {b,d} (by decide),
    agree {c,d} (by decide),
    agree {b,e} (by decide),
    agree {c,e} (by decide),
    agree {a} (by decide),
    agree {b,c,d} (by decide),
    agree {b,c,e} (by decide),
    agree {d,e} (by decide),
    agree {c} (by decide),
    agree {b} (by decide),
    agree {a,b,c} (by decide)]
  have c0 := sub {a,b} {b,d}
  rw [show ({a,b} ∪ {b,d} : Finset Point) = {a,b,d} by decide,
      show ({a,b} ∩ {b,d} : Finset Point) = {b} by decide] at c0
  have c1 := sub {a,c} {c,d}
  rw [show ({a,c} ∪ {c,d} : Finset Point) = {a,c,d} by decide,
      show ({a,c} ∩ {c,d} : Finset Point) = {c} by decide] at c1
  have c2 := sub {a,b} {b,e}
  rw [show ({a,b} ∪ {b,e} : Finset Point) = {a,b,e} by decide,
      show ({a,b} ∩ {b,e} : Finset Point) = {b} by decide] at c2
  have c3 := sub {a,c} {c,e}
  rw [show ({a,c} ∪ {c,e} : Finset Point) = {a,c,e} by decide,
      show ({a,c} ∩ {c,e} : Finset Point) = {c} by decide] at c3
  have c4 := sub {a,b,d} {a,c,d}
  rw [show ({a,b,d} ∪ {a,c,d} : Finset Point) = {a,b,c,d} by decide,
      show ({a,b,d} ∩ {a,c,d} : Finset Point) = {a,d} by decide] at c4
  have c5 := sub {a,b,e} {a,c,e}
  rw [show ({a,b,e} ∪ {a,c,e} : Finset Point) = {a,b,c,e} by decide,
      show ({a,b,e} ∩ {a,c,e} : Finset Point) = {a,e} by decide] at c5
  have c6 := sub {a,d,e} {b,c,d,e}
  rw [show ({a,d,e} ∪ {b,c,d,e} : Finset Point) = {a,b,c,d,e} by decide,
      show ({a,d,e} ∩ {b,c,d,e} : Finset Point) = {d,e} by decide] at c6
  have c7 := sub {a,d} {a,e}
  rw [show ({a,d} ∪ {a,e} : Finset Point) = {a,d,e} by decide,
      show ({a,d} ∩ {a,e} : Finset Point) = {a} by decide] at c7
  have c8 := sub {a,b,c,d} {b,c,d,e}
  rw [show ({a,b,c,d} ∪ {b,c,d,e} : Finset Point) = {a,b,c,d,e} by decide,
      show ({a,b,c,d} ∩ {b,c,d,e} : Finset Point) = {b,c,d} by decide] at c8
  have c9 := sub {a,b,c,e} {b,c,d,e}
  rw [show ({a,b,c,e} ∪ {b,c,d,e} : Finset Point) = {a,b,c,d,e} by decide,
      show ({a,b,c,e} ∩ {b,c,d,e} : Finset Point) = {b,c,e} by decide] at c9
  linarith only [indep,c0,c1,c2,c3,c4,c5,c6,c7,c8,c9]

variable {α : Type*} {r : Rank α} {D E Z : Set α}

lemma ci_bound (dZ : r.c Z D = 0) (eZ : r.c Z E = 0) (X : Set α) :
    r.c Z X ≤ r.c D X - r.c D (E ∪ X) := by
  have a := r.recover Z (show D ⊆ D ∪ X by tauto_set) dZ
  have b := r.recover Z (show E ⊆ E ∪ X by tauto_set) eZ
  have t := r.anti D (show Z ∪ X ⊆ Z ∪ (E ∪ X) by tauto_set)
  linarith only [a,b,t,r.swap Z D X,r.add_cost Z D (E ∪ X)]

lemma intersection (r : Rank α) (Z B C : Set α) :
    r.h Z ≤ r.c Z B + r.c Z C + (r.h B + r.h C - r.h (B ∪ C)) := by
  have a := r.submod (Z ∪ B) (Z ∪ C)
  have b := r.mono (show Z ⊆ (Z ∪ B) ∩ (Z ∪ C) by tauto_set)
  have c := r.mono (show B ∪ C ⊆ Z ∪ B ∪ (Z ∪ C) by tauto_set)
  unfold Rank.c
  linarith

def HasCommon (r : Rank α) (f : Point → α) := ∃ Z, r.c Z {f d} = 0 ∧ r.c Z {f e} = 0 ∧
  r.h Z = r.h {f d} + r.h {f e} - r.h ({f d} ∪ {f e})

theorem HasCommon.nonnegative {f : Point → α} (g : HasCommon r f) :
    0 ≤ ingleton (profile r f) := by
  obtain ⟨Z,hD,hE,size⟩ := g
  have ab := ci_bound hD hE {f b}
  have ac := ci_bound hD hE {f c}
  have h := intersection r Z {f b} {f c}
  unfold ingleton profile
  simp only [slots_insert, show ∀ i, slots f {i} = {f i} by simp [slots]]
  unfold Rank.c at ab ac h
  rw [Set.union_comm {f d} {f b}, Set.union_comm {f e} {f b},
      show {f d} ∪ ({f b} ∪ {f e}) = {f b} ∪ ({f d} ∪ {f e}) by tauto_set] at ab
  rw [Set.union_comm {f d} {f c}, Set.union_comm {f e} {f c},
      show {f d} ∪ ({f c} ∪ {f e}) = {f c} ∪ ({f d} ∪ {f e}) by tauto_set] at ac
  linarith only [h,size,ab,ac]

end GuardedDuality
