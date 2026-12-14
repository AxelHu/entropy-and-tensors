import BiasSpectrum.Incidence
import Mathlib.Algebra.Module.ZMod

/-! Coefficient lifting with no splitting hypothesis on the codomain.
The empty support occurs only in the basis recursion. -/
namespace BiasSpectrum
open Set Filter Topology
noncomputable section

open scoped BigOperators Classical

variable {κ A B : Type} [DecidableEq κ] [Fintype κ] [AddCommGroup A] [AddCommGroup B]
  {N : ℕ} {n : κ → ℕ}

namespace Free

abbrev Data (N : ℕ) (n : κ → ℕ) := ∀ i, Source N n i

def Multi (s : Finset κ) (f : Data N n → A) : Prop :=
  (∀ i ∈ s, LinearAt (input i) f) ∧ (∀ i ∉ s, ∀ x y, f (input i x y) = f x)

variable {s : Finset κ} {i : κ} {f : Data N n → A}

lemma constant (h : Multi ∅ f) (x : Data N n) : f x = f 0 := by
  let v := fun (t : Finset κ) (i : κ) => if i ∈ t then x i else 0
  have H : ∀ t, f (v t) = f 0 := by
    intro t
    induction t using Finset.induction_on with
    | empty => simp [v]; rfl
    | @insert j t _ ih =>
      have he : v (insert j t) = input j (v t) x := by
        funext k
        by_cases hk : j = k
        · subst k;simp [v,input]
        · simp [v,input,hk,Ne.symm hk]
      rw [he,h.2 j (by simp),ih]
  have e : v Finset.univ = x := by funext j;simp [v]
  exact e ▸ H Finset.univ

omit [Fintype κ] in
lemma freeze (hi : i ∉ s) (hf : Multi (insert i s) f) (y : Data N n) :
    Multi s (fun x => f (input i x y)) := by
  have hc : ∀ j, j ≠ i → ∀ x z : Data N n,
      input i (input j x z) y = input j (input i x y) z := by
    intro j hj x z
    funext k
    by_cases h : k = i
    · subst k;simp [input,hj]
    · simp [input,Ne.symm h]
  constructor
  · intro j hj x z w
    have hn : j ≠ i := by rintro rfl;contradiction
    simpa only [hc j hn] using hf.1 j (Finset.mem_insert_of_mem hj) (input i x y) z w
  · intro j hj x z
    by_cases he : j = i
    · subst j
      have e : input i (input i x z) y = input i x y := by
        funext a
        by_cases ha : i = a <;> simp [input,ha]
      exact congrArg f e
    simpa only [hc _ he] using hf.2 j (by simp [he,hj]) (input i x y) z

def unit (N : ℕ) (n : κ → ℕ) (i : κ) (j : Fin (n i)) : Data N n :=
  Pi.single i (Pi.single j 1)

section
variable [Module (ZMod N) A]

omit [Fintype κ] in
lemma expansion (h : LinearAt (input i) f) (x : Data N n) :
    f x = ∑ j : Fin (n i), x i j • f (input i x (unit N n i j)) := by
  let a := packHom (fun y => f (input i x y)) (h x)
  have he : input i x (∑ j, x i j • unit N n i j) = x := by
    funext k
    by_cases hk : i = k
    · subst k
      funext j
      simp [input,unit,Finset.sum_apply,Pi.single_apply]
    · simp [input,hk]
  have e := map_sum a (fun j => x i j • unit N n i j) Finset.univ
  simp only [ZMod.map_smul] at e
  exact (congrArg f he.symm).trans e

omit [Fintype κ] in
lemma attach (hi : i ∉ s) (hf : Multi s f) (j : Fin (n i)) :
    Multi (insert i s) (fun x => x i j • f x) := by
  constructor
  · intro k hk x y z
    rcases Finset.mem_insert.mp hk with rfl|h
    · simp [hf.2 k hi,input,add_smul]
    · have he : k ≠ i := by rintro rfl;contradiction
      dsimp only
      rw [hf.1 _ h x y z,smul_add]
      simp [input,he]
  · intro k hk x y
    simp only [Finset.mem_insert,not_or] at hk
    dsimp only
    rw [hf.2 k hk.2]
    simp [input,hk.1]
end

theorem lift_multi [Module (ZMod N) A] [Module (ZMod N) B] (π : B →+ A)
    (hπ : Function.Surjective π) (hf : Multi s f) :
    ∃ g : Data N n → B, Multi s g ∧ ∀ x, π (g x) = f x := by
  induction s using Finset.induction_on generalizing f with
  | empty =>
    obtain ⟨b,hb⟩ := hπ (f 0)
    exact ⟨fun _ => b,⟨by simp,fun _ _ _ _ => rfl⟩,fun x => hb.trans (constant hf x).symm⟩
  | @insert i s hi ih =>
    choose g hg hπg using fun j : Fin (n i) => ih (freeze hi hf (unit N n i j))
    refine ⟨fun x => ∑ j, x i j • g j x,⟨?_,?_⟩,?_⟩
    · intro k hk x y z
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun j _ => (attach hi (hg j) j).1 k hk x y z
    · intro k hk x y
      exact Finset.sum_congr rfl fun j _ => (attach hi (hg j) j).2 k hk x y
    · intro x
      rw [map_sum]
      simp only [ZMod.map_smul,hπg]
      exact (expansion (hf.1 i (Finset.mem_insert_self _ _)) x).symm

theorem lift_atom {t : Slot κ} (π : B →+ A) (hπ : Function.Surjective π)
    (ann : ∀ b : B, N • b = 0) (hf : Atom t f) :
    ∃ g : Data N n → B, Atom t g ∧ ∀ x, π (g x) = f x := by
  have ann' : ∀ a : A, N • a = 0 := by
    intro a
    obtain ⟨b,rfl⟩ := hπ a
    rw [←map_nsmul,ann,map_zero]
  letI := AddCommGroup.zmodModule ann'
  letI := AddCommGroup.zmodModule ann
  exact lift_multi π hπ (s:=t.val) hf

#print axioms lift_atom
end Free


end
end BiasSpectrum
