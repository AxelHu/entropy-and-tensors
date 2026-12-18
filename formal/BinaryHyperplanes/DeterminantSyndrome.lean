import BinaryHyperplanes.Transposition
import BinaryHyperplanes.Discrepancy
import Mathlib.Tactic

/-! The determinant's Boolean syndrome in the original paper's diagonal
coordinates, together with one transverse functional evaluation. -/

noncomputable section
open Finset Module

namespace BinaryHyperplanes.DeterminantSyndrome

variable {W I : Type*} [AddCommGroup W] [Module K W] [FiniteDimensional K W]
  [Fintype (Dual K W)] [Fintype I] [DecidableEq I]
  {w : I→I→W}

private theorem sign_cast (σ : Equiv.Perm I) : (((Equiv.Perm.sign σ : ℤˣ) : ℤ) : K)=1 := by
  rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with e|e
  · simp [e]
  · simp only [e,Units.val_neg,Units.val_one,Int.cast_neg,Int.cast_one]
    exact neg_eq_iff_add_eq_zero.mpr (twice 1)

private def rawTerm (w : I→I→W) (σ : Equiv.Perm I) (c : Dual K W) : K :=
  ∏ i,c (w (σ i) i)

omit [FiniteDimensional K W] [Fintype (Dual K W)] in
private theorem det_eq_sum (w : I→I→W) (c : Dual K W) :
    (pencil w c).det=∑ σ : Equiv.Perm I,rawTerm w σ c := by
  rw [Matrix.det_apply']
  exact sum_congr rfl fun σ _ => by rw [sign_cast,one_mul]; rfl

omit [FiniteDimensional K W] in
theorem determinant_even (w : I→I→W) (dim : finrank K W=Fintype.card I+1) :
    (∑ c : Dual K W,(pencil w c).det)=0 := by
  classical
  simp_rw [det_eq_sum]
  rw [sum_comm]
  apply sum_eq_zero
  intro σ _
  let S := (univ : Finset I).image (fun j => w (σ j) j)
  have small : S.card<finrank K W := by
    have le : S.card≤Fintype.card I := card_image_le.trans_eq card_univ
    omega
  apply parity S small
  intro c d h
  exact prod_congr rfl fun i _ => h _ (mem_image_of_mem _ (mem_univ _))

omit [FiniteDimensional K W] in
theorem determinant_second_moment (sym : ∀ i j,w i j=w j i)
    (dim : finrank K W=Fintype.card I+1)
    (z : Dual K W) (nz : z≠0) (diag : ∀ i,z (w i i)=0)
    (uniq : ∀ c : Dual K W,(∀ i,c (w i i)=0) → c=0 ∨ c=z)
    (onto : ∀ a : I→K,∃ c : Dual K W,∀ i,c (w i i)=a i)
    (i j : I) :
    (∑ c : Dual K W,(pencil w c).det*c (w i i)*c (w j j))=z (w i j) := by
  calc
    _ = ∑ c : Dual K W,
      (((1+c (w i i))*(1+c (w j j)))* (pencil w c).det +
      ((1+c (w i i))*(1+c (w i i)))* (pencil w c).det +
      ((1+c (w j j))*(1+c (w j j)))* (pencil w c).det + (pencil w c).det) := by
      apply sum_congr rfl
      intro c _
      let a := c (w i i)
      let b := c (w j j)
      let D := (pencil w c).det
      calc
        D*a*b = (a*b)*D := by ring
        _ = ((1+a)*(1+b)+(1+a)*(1+a)+(1+b)*(1+b)+1)*D :=
          congrArg (·*D) (bitsum a b)
        _ = _ := by ring
    _ = _ := by
      rw [sum_add_distrib,sum_add_distrib,sum_add_distrib,
        moment sym dim z nz diag uniq onto,moment sym dim z nz diag uniq onto,
        moment sym dim z nz diag uniq onto,diag,diag,determinant_even w dim]
      simp only [add_zero]

omit [FiniteDimensional K W] in
theorem determinant_diagonal_first_moment (sym : ∀ i j,w i j=w j i)
    (dim : finrank K W=Fintype.card I+1)
    (z : Dual K W) (nz : z≠0) (diag : ∀ i,z (w i i)=0)
    (uniq : ∀ c : Dual K W,(∀ i,c (w i i)=0) → c=0 ∨ c=z)
    (onto : ∀ a : I→K,∃ c : Dual K W,∀ i,c (w i i)=a i)
    (i : I) :
    (∑ c : Dual K W,(pencil w c).det*c (w i i))=0 := by
  have h := determinant_second_moment sym dim z nz diag uniq onto i i
  simp_rw [mul_assoc,selfmul,diag] at h
  exact h

omit [FiniteDimensional K W] [Fintype (Dual K W)] [DecidableEq I] in
private theorem rawReverse (sym : ∀ i j,w i j=w j i) (σ : Equiv.Perm I) (c : Dual K W) :
    rawTerm w σ c=rawTerm w σ⁻¹ c := by
  unfold rawTerm
  apply Fintype.prod_equiv σ
  intro k
  rw [show σ⁻¹ (σ k)=k from σ.symm_apply_apply k,sym]

omit [FiniteDimensional K W] in
private theorem nonidentity_involution (sym : ∀ i j,w i j=w j i)
    (dim : finrank K W=Fintype.card I+1) (q : W) (σ : Equiv.Perm I)
    (ne : σ≠1) (fixed : σ⁻¹=σ) : (∑ c : Dual K W,c q*rawTerm w σ c)=0 := by
  classical
  obtain ⟨k,hk⟩ : ∃ k,σ k≠k := by
    by_contra! h
    exact ne (Equiv.ext h)
  have inv (j : I) : σ (σ j)=j := by
    have a := σ.symm_apply_apply j
    rwa [show σ.symm=σ from fixed] at a
  let S := insert q (((univ : Finset I).erase k).image fun j => w (σ j) j)
  have card : S.card<finrank K W := by
    have le := card_insert_le q (((univ : Finset I).erase k).image fun j => w (σ j) j)
    have le' := card_image_le (f:=fun j => w (σ j) j) (s:=(univ : Finset I).erase k)
    rw [card_erase_of_mem (mem_univ _),card_univ] at le'
    have p : 0<Fintype.card I := Fintype.card_pos_iff.mpr ⟨k⟩
    dsimp [S]
    omega
  apply parity S card
  intro c d h
  have cq := h q (mem_insert_self _ _)
  rw [cq]
  congr 1
  apply prod_congr rfl
  intro j _
  by_cases he : j=k
  · subst j
    have m : w (σ k) k∈S := by
      apply mem_insert_of_mem
      refine mem_image.mpr ⟨σ k,mem_erase.mpr ⟨hk,mem_univ _⟩,?_⟩
      rw [inv,sym]
    exact h _ m
  · exact h _ (mem_insert_of_mem (mem_image_of_mem _ (mem_erase.mpr ⟨he,mem_univ _⟩)))

omit [FiniteDimensional K W] in
/-- A transverse evaluation has determinant first moment one, provided
that all the coordinate evaluations equal one at exactly one dual point.
The cancellation uses same-sign involution pairs in characteristic two. -/
theorem determinant_transverse_first_moment (sym : ∀ i j,w i j=w j i)
    (dim : finrank K W=Fintype.card I+1) (q : W)
    (coord : ∃! c : Dual K W, c q=1 ∧ ∀ i,c (w i i)=1) :
    (∑ c : Dual K W,c q*(pencil w c).det)=1 := by
  classical
  simp_rw [det_eq_sum,mul_sum]
  rw [sum_comm,←add_sum_erase _ _ (mem_univ (1:Equiv.Perm I))]
  have erase : (∑ σ∈univ.erase (1:Equiv.Perm I),∑ c : Dual K W,c q*rawTerm w σ c)=0 := by
    apply sum_involution (fun σ _ => σ⁻¹)
    · intro σ _
      have h : (∑ c,c q*rawTerm w σ c)=(∑ c,c q*rawTerm w σ⁻¹ c) :=
        sum_congr rfl fun c _ => by rw [rawReverse sym σ c]
      rw [←h,twice]
    · intro σ hs ne eq
      exact ne (nonidentity_involution sym dim q σ (mem_erase.mp hs).1 eq)
    · intro σ _; exact inv_inv σ
    · intro σ hs
      exact mem_erase.mpr ⟨fun t => (mem_erase.mp hs).1 (by rw [←inv_inv σ,t,inv_one]),mem_univ _⟩
  rw [erase,add_zero]
  obtain ⟨c,hc,only⟩ := coord
  rw [sum_eq_single_of_mem c (mem_univ _)]
  · simp only [hc.1,rawTerm,Equiv.Perm.one_apply,hc.2,prod_const_one,one_mul]
  · intro d _ dn
    by_cases dq : d q=0
    · simp [dq]
    · have dOne : d q=1 := (bit _).resolve_left dq
      have n : ∃ i,d (w i i)=0 := by
        by_contra! no
        exact dn (only d ⟨dOne,fun i => (bit _).resolve_left (no i)⟩)
      obtain ⟨i,hi⟩ := n
      unfold rawTerm
      rw [prod_eq_zero (mem_univ i) (show d (w ((1:Equiv.Perm I) i) i)=0 from hi),mul_zero]


omit [FiniteDimensional K W] [Fintype (Dual K W)] [Fintype I] [DecidableEq I] in
/-- The diagonal evaluations together with the transverse coordinate
give exactly one point with all coordinates one. -/
theorem unique_transverse_ones (z : Dual K W) (q : W) (qz : z q=1)
    (diag : ∀ i,z (w i i)=0)
    (uniq : ∀ c : Dual K W,(∀ i,c (w i i)=0) → c=0 ∨ c=z)
    (onto : ∀ a : I→K,∃ c : Dual K W,∀ i,c (w i i)=a i) :
    ∃! c : Dual K W, c q=1 ∧ ∀ i,c (w i i)=1 := by
  obtain ⟨d,hd⟩ := onto fun _ => 1
  have exists_point : ∃ c : Dual K W, c q=1 ∧ ∀ i,c (w i i)=1 := by
    rcases bit (d q) with z0|z1
    · exact ⟨d+z,by simp [z0,qz],fun i => by simp [hd i,diag i]⟩
    · exact ⟨d,z1,hd⟩
  obtain ⟨c,hq,hc⟩ := exists_point
  refine ⟨c,⟨hq,hc⟩,fun y hy => ?_⟩
  have u (i : I) : (y-c) (w i i)=0 := by simp [hy.2 i,hc i]
  rcases uniq (y-c) u with h|h
  · exact sub_eq_zero.mp h
  · have e := congrArg (fun f : Dual K W => f q) h
    simp [hy.1,hq,qz] at e

omit [FiniteDimensional K W] in
theorem determinant_transverse_from_coordinates (sym : ∀ i j,w i j=w j i)
    (dim : finrank K W=Fintype.card I+1) (z : Dual K W) (q : W) (qz : z q=1)
    (diag : ∀ i,z (w i i)=0)
    (uniq : ∀ c : Dual K W,(∀ i,c (w i i)=0) → c=0 ∨ c=z)
    (onto : ∀ a : I→K,∃ c : Dual K W,∀ i,c (w i i)=a i) :
    (∑ c : Dual K W,c q*(pencil w c).det)=1 :=
  determinant_transverse_first_moment sym dim q (unique_transverse_ones z q qz diag uniq onto)

end BinaryHyperplanes.DeterminantSyndrome
