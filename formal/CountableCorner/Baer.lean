import CountableCorner.Threshold
import CountableCorner.Countable

/-! The repeated test forces countable self-injectivity. Express the
countable Baer criterion first in graph form. -/
namespace CountableCorner
open Submodule Finset
noncomputable section
universe u
variable {R : Type u} [CommRing R] {e : R}

open LayerCriterion Cardinal
variable {U : Submodule R (R × R)}

def GraphLike (U : Submodule R (R × R)) : Prop := ∀ z ∈ U, z.1 = 0 → z.2 = 0

def Baer (R : Type u) [CommRing R] : Prop :=
  ∀ U : Submodule R (R × R), CG U → GraphLike U → ∃ t : R, ∀ z ∈ U, z.1*t = z.2

def solutions (U : Submodule R (R × R)) : Ideal R where
  carrier := {a | ∃ b : R, ∀ z ∈ U, a*z.2 = b*z.1}
  zero_mem' := ⟨0,by simp⟩
  add_mem' := by
    rintro a b ⟨c,k⟩ ⟨d,t⟩
    exact ⟨c+d,fun z u => by rw [add_mul,k _ u,t _ u,add_mul]⟩
  smul_mem' := by
    rintro r x ⟨c,k⟩
    exact ⟨r*c,fun z u => by rw [smul_eq_mul,mul_assoc,k _ u,mul_assoc]⟩

lemma GraphLike.ann (u : GraphLike U) {z : R × R} (hz : z ∈ U)
    {r : R} (k : r*z.1 = 0) : r*z.2 = 0 :=
  u _ (U.smul_mem r hz) k

lemma GraphLike.propagate (u : GraphLike U) {z : R × R} (hz : z ∈ U)
    {a b : R} (p : a*z.2 = b*z.1) (n : ℕ) (r : R) (k : r*a^n = 0) :
    r*b^n*z.2 = 0 := by
  induction n generalizing r with
  | zero => simp at k;simp [k]
  | succ n ih =>
    have e := ih (r*a) (by rw [mul_assoc,←pow_succ'];exact k)
    apply u.ann hz
    rw [pow_succ,←mul_assoc,mul_assoc _ b,←p,←mul_assoc,mul_right_comm r]
    exact e

lemma GraphLike.local_solution (u : GraphLike U) (g : GoodPlane U) (d : RegularPowers R)
    (m : Ideal R) (hm : m.IsMaximal) : ¬solutions U ≤ m := by
  obtain ⟨⟨a,b⟩,t,h⟩ := g m hm
  have p (z) (hz : z ∈ U) : a*z.2 = b*z.1 := by
    have k := u _ (U.sub_mem (U.smul_mem a hz) (h z hz).1)
      (show a*z.1 - z.1*a = 0 by rw [mul_comm,sub_self])
    change a*z.2 - z.1*b = 0 at k
    rw [sub_eq_zero,mul_comm z.1] at k
    exact k
  intro q
  have am : a ∈ m := q (show a ∈ solutions U from ⟨b,p⟩)
  have nb := t.resolve_left (not_not_intro am)
  obtain ⟨x,hx,n,w⟩ := kill_pow d hm.isPrime am
  have v : x*b^n ∈ solutions U :=
    ⟨0,fun z hz => by rw [zero_mul];exact u.propagate hz (p z hz) n x w⟩
  exact nb (hm.isPrime.mem_of_pow_mem _ ((hm.isPrime.mem_or_mem (q v)).resolve_left hx.1))

lemma baer_of_test (t : Test R ℵ₀) : Baer R := by
  intro U cg g
  have p : GoodPlane U := by
    obtain ⟨c,rfl⟩ := cg
    exact good (t _ size_top _ (size_range _ _))
  have top : solutions U = ⊤ := by
    by_contra n
    obtain ⟨m,hm,k⟩ := Ideal.exists_le_maximal _ n
    exact g.local_solution p (local_data t).powers m hm k
  obtain ⟨b,k⟩ := (show (1:R) ∈ solutions U by rw [top];trivial)
  exact ⟨b,fun z hz => by rw [mul_comm,←k z hz,one_mul]⟩

end
end CountableCorner
