import Mathlib.Algebra.BigOperators.Pi
import Mathlib.Algebra.Group.Subgroup.Finite
import Mathlib.Algebra.Field.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise

/-!
The surviving form parameter on a binary first-kind simple factor,
after multiplying by the Gram matrix. Only rank-one congruence
operations are used. The field input is perfectness.
-/
namespace PolarSigns

variable {I K : Type*} [LinearOrder I] [Fintype I] [Field K]

abbrev Table (I K : Type*) := I → I → K
def Sym (b : Table I K) := ∀ i j, b i j = b j i
def Alt (b : Table I K) := Sym b ∧ ∀ i, b i i = 0

def diagOne (i : I) (a : K) : Table I K := fun x y => if x = i ∧ y = i then a else 0

def symmetrize (b : Table I K) : Table I K := fun i j => b i j + b j i

def Param (L : AddSubgroup (Table I K)) : Prop :=
    (∀ b ∈ L, Sym b) ∧ (∀ b, symmetrize b ∈ L) ∧
    ∀ b ∈ L, ∀ i j s, diagOne i (s^2 * b j j) ∈ L

omit [Fintype I] in
theorem all_alt {L : AddSubgroup (Table I K)} (h : Param L)
    (b : Table I K) (a : Alt b) : b ∈ L := by
  let t : Table I K := fun i j => if i < j then b i j else 0
  have e : b = symmetrize t := by
    funext i j
    rcases lt_trichotomy i j with lt | eq | gt
    · simp [symmetrize,t,lt,not_lt.mpr lt.le]
    · subst j; simp [symmetrize,t,a.2]
    · simp [symmetrize,t,gt,not_lt.mpr gt.le,a.1 i j]
  rw [e]; exact h.2.1 _

theorem residue_parameter (perfect : ∀ a : K, ∃ s, s^2 = a)
    {L : AddSubgroup (Table I K)} (h : Param L) :
    (∀ b, b ∈ L ↔ Alt b) ∨ (∀ b, b ∈ L ↔ Sym b) := by
  by_cases diag : ∀ b ∈ L, ∀ i, b i i = 0
  · exact Or.inl fun b => ⟨fun hb => ⟨h.1 b hb,diag b hb⟩,all_alt h b⟩
  push Not at diag
  obtain ⟨a,ha,j,hj⟩ := diag
  have one (i : I) (x : K) : diagOne i x ∈ L := by
    obtain ⟨s,hs⟩ := perfect (x / a j j)
    simpa only [hs,div_mul_cancel₀ _ hj] using h.2.2 a ha i j s
  right
  intro b
  refine ⟨h.1 b,fun hb => ?_⟩
  let d := ∑ i, diagOne i (b i i)
  have hd : d ∈ L := L.sum_mem fun i _ => one i _
  have de (i j : I) : d i j = if i = j then b i i else 0 := by
    simp only [d,Finset.sum_apply,diagOne]
    rw [Finset.sum_eq_single i]
    · simp [eq_comm]
    · intro k _ hk; simp [Ne.symm hk]
    · simp
  have aux : Alt (b - d) := by
    constructor
    · intro i j
      by_cases e : i = j
      · rw [e]
      · simp [de,hb i j,e,Ne.symm e]
    · intro i; simp [de]
  simpa using L.add_mem (all_alt h _ aux) hd

end PolarSigns
