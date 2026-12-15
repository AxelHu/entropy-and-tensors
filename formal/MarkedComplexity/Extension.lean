import MarkedComplexity.Representation

namespace MarkedComplexity.Deduction
open Finset
variable {A : Type} [AddCommGroup A] {n : ℕ}
variable {f : Word n → A}

def piece (i : Fin n) (x : Word n) : Word n := Pi.single i (x i)
def oneAt (i : Fin n) : Word n := Pi.single i 1

lemma val_piece (f : Word n → A) (i : Fin n) (x : Word n) :
    f (piece i x) = val (f (oneAt i) - f 0) (x i) + f 0 := by
  unfold piece
  rcases binary (x i) with h|h
  · rw [h,Pi.single_zero,val_zero,zero_add]
  · rw [h,val_one,sub_add_cancel]
    rfl

lemma pol_piece (f : Word n → A) (i j : Fin n) (x : Word n) :
    pol f (piece i x) (piece j x) =
    val (pol f (oneAt i) (oneAt j)) (x i * x j) := by
  unfold piece
  rcases binary (x i) with h|h
  · rw [h,Pi.single_zero,zero_mul,val_zero]
    simp [pol]
  · rw [h,one_mul]
    rcases binary (x j) with e|e
    · rw [e,Pi.single_zero,val_zero]
      simp [pol]
    · rw [e,val_one]
      rfl

lemma fits_polar (hd : Halves A) (q : Quad f) (i : Fin n) (s : Finset (Fin n)) :
    Fits (fun x ↦ pol f (piece i x) (∑ j ∈ s, piece j x)) := by
  induction s using Finset.induction_on with
  | empty =>
    convert fits_const (n := n) (0 : A) using 1
    ext x
    simp [pol]
  | @insert j s hj ih =>
    simp_rw [sum_insert hj, pol_right q, pol_piece]
    exact (fits_product hd i j _ (twice_pol q _ _)).add ih

lemma fits_partial (hd : Halves A) (q : Quad f) (s : Finset (Fin n)) :
    Fits (fun x ↦ f (∑ i ∈ s, piece i x)) := by
  induction s using Finset.induction_on with
  | empty =>
    simp only [sum_empty]
    exact fits_const _
  | @insert i s hi ih =>
    have e : ∀ x y, f (x+y) = pol f x y + f x + f y - f 0 := by
      intro x y
      unfold pol
      abel
    simp_rw [sum_insert hi,e (piece i _) _, val_piece]
    exact (((fits_polar hd q i s).add
      ((fits_val hd (scans_at i) _ (four_single q _)).add (fits_const _))).add ih).sub
      (fits_const _)

theorem fits_quad (hd : Halves A) (q : Quad f) : Fits f := by
  have e : ∀ x : Word n, ∑ i, piece i x = x := by
    intro x
    ext j
    rw [Finset.sum_apply, sum_eq_single j]
    · simp [piece]
    · intro k _ hk
      exact Pi.single_eq_of_ne (Ne.symm hk) _
    · simp
  simpa only [e] using fits_partial hd q univ

def system : Datum where
  X := V
  I := Option J
  W _ := F
  r := fun i ↦ match i with
    | none => read mark
    | some j => read (row j)

def marked : Track box system :=
  fun j i p ↦ j = (none : Option J) ∧ i = far ∧ p = false

/-- Every circle-valued exact identity on every block transfers. -/
theorem transfer (hd : Halves A) (n : ℕ) : Sound marked n A := by
  intro f hf
  obtain ⟨c,g,hg⟩ := fits_quad hd (quadratic f hf)
  let k : Test system n A := fun j ↦ match j with
    | none => f far
    | some i => fun x ↦ -g i x
  refine ⟨k,?_,?_⟩
  · have h : ∀ x : Data n, ∑ j : Option J, k j (system.r j ∘ x) = c := by
      intro x
      rw [Fintype.sum_option]
      change f far (project mark x) + (∑ i, -g i (project (row i) x)) = c
      rw [hg,sum_neg_distrib,add_neg_cancel_right]
    exact fun x y ↦ (h x).trans (h y).symm
  · rintro _ _ _ ⟨rfl,rfl,rfl⟩
    exact ⟨rfl,fun _ ↦ rfl⟩

end MarkedComplexity.Deduction
