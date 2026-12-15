import MarkedComplexity.Bold
import Mathlib.Tactic.IntervalCases

/-! Scalar generalized convolution of degree three. -/
namespace MarkedComplexity.Deduction
open Finset

def omitted : Fin 4 → Bits → Corners := ![
    fun x ↦ (x.2.1,x.2.2.1,x.2.2.2),
    fun x ↦ (x.1,x.2.2.1,x.2.2.2),
    fun x ↦ (x.1,x.2.1,x.2.2.2),
    fun x ↦ (x.1,x.2.1,x.2.2.1)]

def gc : Datum where
  X := Bits
  I := Option (Fin 4)
  W i := match i with
    | none => F
    | some _ => Corners
  r i := match i with
    | none => fun x ↦ x.1 + x.2.1 + x.2.2.1 + x.2.2.2
    | some j => omitted j

/-- Negative proper monomials in parity, assigned by first absent variable. -/
def other : Fin 4 → Corners → ZMod 8 := ![
  fun z ↦ -bit (z.1 + z.2.1 + z.2.2),
  fun z ↦ -bit z.1 * (1 - 2 * bit (z.2.1 + z.2.2)),
  fun z ↦ 2 * bit z.1 * bit z.2.1 * (1 - 2 * bit z.2.2),
  fun z ↦ -4 * bit z.1 * bit z.2.1 * bit z.2.2]

def GCinput : Test gc 1 (ZMod 8) :=
  fun i ↦ match i with
  | none => fun z ↦ bit (z 0)
  | some j => fun z ↦ other j (z 0)

set_option maxHeartbeats 1000000 in
theorem gc_parity : ∀ x : Bits, ∑ i : Option (Fin 4),
    GCinput i (fun _ ↦ gc.r i x) = 0 := by
  decide +kernel

theorem gc_exact : Exact gc GCinput := by
  intro x y
  have ex : x = fun _ ↦ x 0 := funext fun i ↦ congrArg _ (Subsingleton.elim i 0)
  have ey : y = fun _ ↦ y 0 := funext fun i ↦ congrArg _ (Subsingleton.elim i 0)
  rw [ex,ey]
  exact (gc_parity (x 0)).trans (gc_parity (y 0)).symm

def pair : Datum where
  X := V × V
  I := Bool × J
  W _ := F
  r j x := read (row j.2) (if j.1 then x.2 else x.1)

def trackPair : Track gc pair :=
  fun j i p ↦ i = (none : Option (Fin 4)) ∧ p = j.1

def balanced : Prop := ∑ j : Bool × J, sgn j.1 (1 : ℤ) = 0

/-- Vanishing of signed tensor powers after testing on arbitrary vectors. -/
def moments (t : ℕ) : Prop :=
  ∀ x : Fin t → V × V, ∑ j : Bool × J, sgn j.1 (∏ i, (pair.r j (x i) : F)) = 0

lemma square (x : F) : x * x = x := by revert x; decide

lemma lower (t : ℕ) (ht : 1 ≤ t) (ht' : t ≤ 3) (x : Fin t → V) :
    ∑ j, ∏ i, read (row j) (x i) = 0 := by
  interval_cases t
  · have h := cube_relation (x 0) (x 0) (x 0)
    simpa only [Fin.prod_univ_one,square] using h
  · have h := cube_relation (x 0) (x 0) (x 1)
    simpa only [Fin.prod_univ_two,square] using h
  · simpa only [Fin.prod_univ_succ,Fin.cons_zero,Fin.cons_succ,
      Fin.succ_zero_eq_one,Finset.prod_empty,Fintype.prod_empty,mul_one,mul_assoc]
      using cube_relation (x 0) (x 1) (x 2)

theorem pair_moments (t : ℕ) (ht : 1 ≤ t) (ht' : t ≤ 3) : moments t := by
  intro x
  rw [Fintype.sum_prod_type,Fintype.sum_bool]
  change (∑ j, -(∏ i, read (row j) (x i).2)) + (∑ j, ∏ i, read (row j) (x i).1) = 0
  rw [sum_neg_distrib,lower t ht ht' (fun i ↦ (x i).2),
    lower t ht ht' (fun i ↦ (x i).1),neg_zero,zero_add]

theorem pair_fails : ¬Sound trackPair 1 (ZMod 8) := by
  intro h
  obtain ⟨g,hg,hp⟩ := h _ gc_exact
  let f : J → F → ZMod 8 := fun j z ↦ g (false,j) (fun _ ↦ z)
  have he : ∀ x : V, ∑ j, f j (read (row j) x) = ∑ j, f j 0 := by
    intro x
    have ex := hg (fun _ ↦ (x,(0 : V))) (fun _ ↦ ((0 : V),(0 : V)))
    change (∑ j : Bool × J, g j (fun _ ↦ pair.r j (x,0))) =
      ∑ j : Bool × J, g j (fun _ ↦ pair.r j (0,0)) at ex
    rw [Fintype.sum_prod_type,Fintype.sum_prod_type,
      Fintype.sum_bool,Fintype.sum_bool] at ex
    have hzero : ∀ i, read (row i) 0 = 0 := by simp [read]
    simp only [pair, Bool.false_eq_true,↓reduceIte,hzero] at ex
    exact add_left_cancel ex
  have h4 := four f he
  have eq : ∀ z : F, f 0 z = bit z := fun z ↦
    matched (hp (false,(0 : J)) none false ⟨rfl,rfl⟩) (fun _ ↦ z)
  rw [eq,eq] at h4
  revert h4
  decide +kernel

theorem convolution :
    balanced ∧ (∀ t, 1 ≤ t → t ≤ 3 → moments t) ∧ ¬Proves trackPair := by
  exact ⟨by unfold balanced; decide +kernel, pair_moments, fun h ↦ pair_fails (sound h _ _)⟩

end MarkedComplexity.Deduction
