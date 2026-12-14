import WordSpectrum.Diagonal
import Mathlib.GroupTheory.Perm.Fin

/-! The two ways to insert the outer variable in a noncommutative monomial. -/
noncomputable section
namespace WordSpectrum
open BiasSpectrum Set Filter Topology
open scoped BigOperators Classical Ordinal

variable {n : ℕ}

def front (σ : Equiv.Perm (Fin n)) : Equiv.Perm (Fin (n+1)) :=
  Equiv.Perm.decomposeFin.symm (0,σ)

def back (σ : Equiv.Perm (Fin n)) := front σ * finRotate (n+1)

@[simp] lemma front_zero (σ : Equiv.Perm (Fin n)) : front σ 0 = 0 :=
  Equiv.Perm.decomposeFin_symm_apply_zero _ _

@[simp] lemma front_succ (σ : Equiv.Perm (Fin n)) (i : Fin n) :
    front σ i.succ = (σ i).succ := by
  simp [front, Equiv.Perm.decomposeFin_symm_apply_succ]

@[simp] lemma back_last (σ : Equiv.Perm (Fin n)) : back σ (Fin.last n) = 0 := by
  rw [back,Equiv.Perm.mul_apply,finRotate_last,front_zero]

@[simp] lemma back_cast (σ : Equiv.Perm (Fin n)) (i : Fin n) :
    back σ i.castSucc = (σ i).succ := by
  have h : finRotate (n+1) i.castSucc = i.succ := finRotate_of_lt i.isLt
  rw [back,Equiv.Perm.mul_apply,h,front_succ]

lemma front_one (σ : Equiv.Perm (Fin n)) : front σ = 1 ↔ σ = 1 := by
  constructor
  · intro h;apply Equiv.ext;intro i
    exact Fin.succ_injective _ (by rw [←front_succ,h];rfl)
  · rintro rfl;apply Equiv.ext;intro i
    cases i using Fin.cases <;> simp

lemma back_ne (σ : Equiv.Perm (Fin (n+1))) : back σ ≠ 1 := by
  intro h
  have e := back_last σ
  rw [h,Equiv.Perm.one_apply] at e
  have := congrArg Fin.val e
  simp at this

def openBracket (c : Symbol n) : Symbol (n+1) :=
  fun τ => ∑ σ, ((if front σ = τ then c σ else 0) - (if back σ = τ then c σ else 0))

def dynkin : (n : ℕ) → Symbol (n+1)
  | 0 => fun σ => if σ = 1 then 1 else 0
  | n+1 => openBracket (dynkin n)

lemma dynkin_one (n : ℕ) : dynkin n 1 = 1 := by
  induction n with
  | zero => simp [dynkin]
  | succ n ih => simp [dynkin,openBracket,front_one,back_ne,ih]

theorem dynkin_primitive (n : ℕ) : Primitive (dynkin n) := by
  intro p hp
  haveI : Fact p.Prime := ⟨hp⟩
  exact ⟨1,by rw [dynkin_one,Int.cast_one];exact one_ne_zero⟩

end WordSpectrum
