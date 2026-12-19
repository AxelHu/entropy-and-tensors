import Mathlib.LinearAlgebra.LinearIndependent.Lemmas
import BinaryHyperplanes.SyndromeWeight
import Mathlib.LinearAlgebra.Dimension.Constructions

/-! Elementary alternating elimination in the paper's original
coordinates, retaining the actual dimension of the matrix image. -/

noncomputable section
open Finset Matrix LinearMap

namespace BinaryHyperplanes.Alternating

variable {I : Type*} [Fintype I] [DecidableEq I]

def col (C : Matrix I I K) (a : I) : I→K := fun i => C i a

def cut (C : Matrix I I K) (a b : I) : Matrix I I K :=
  C - (vecMulVec (col C b) (col C a) + vecMulVec (col C a) (col C b))

omit [Fintype I] [DecidableEq I] in
theorem cut_symm (C : Matrix I I K) (sym : ∀ i j, C i j=C j i) (a b : I) (i j : I) :
    cut C a b i j=cut C a b j i := by
  simp only [cut,Matrix.sub_apply,Matrix.add_apply,vecMulVec,Matrix.of_apply,col]
  rw [sym i j]
  ring

omit [Fintype I] [DecidableEq I] in
theorem cut_diag (C : Matrix I I K) (diag : ∀ i, C i i=0) (a b i : I) :
    cut C a b i i=0 := by
  simp only [cut,Matrix.sub_apply,Matrix.add_apply,vecMulVec,Matrix.of_apply,col,diag,
    mul_comm (C i b) (C i a),twice,sub_zero]

omit [DecidableEq I] in
private theorem cut_mulVec (C : Matrix I I K) (sym : ∀ i j,C i j=C j i)
    (a b : I) (x : I→K) :
    cut C a b *ᵥ x =
      C *ᵥ x - ((C *ᵥ x) a • col C b + (C *ᵥ x) b • col C a) := by
  rw [cut,sub_mulVec,add_mulVec,vecMulVec_mulVec,vecMulVec_mulVec]
  have dot (i : I) : col C i ⬝ᵥ x=(C *ᵥ x) i := by
    apply sum_congr rfl
    intro j _
    rw [col,sym j i]
  rw [dot,dot]
  ext j
  simp

private theorem col_mem (C : Matrix I I K) (i : I) :
    col C i∈LinearMap.range C.mulVecLin := by
  refine ⟨Pi.single i 1,?_⟩
  change C *ᵥ Pi.single i 1 = col C i
  exact mulVec_single_one C i

private def V (C : Matrix I I K) := LinearMap.range C.mulVecLin

private theorem cutRangeLE (C : Matrix I I K) (sym : ∀ i j,C i j=C j i)
    (a b : I) : V (cut C a b)≤V C := by
  rintro y ⟨x,rfl⟩
  change cut C a b *ᵥ x∈V C
  rw [cut_mulVec C sym]
  exact (V C).sub_mem ⟨x,rfl⟩ ((V C).add_mem ((V C).smul_mem _ (col_mem C b))
    ((V C).smul_mem _ (col_mem C a)))

omit [DecidableEq I] in
private theorem cutRange_a (C : Matrix I I K) (sym : ∀ i j,C i j=C j i)
    (diag : ∀ i,C i i=0) (a b : I) (one : C a b=1)
    {y : I→K} (hy : y∈V (cut C a b)) : y a=0 := by
  obtain ⟨x,rfl⟩ := hy
  change (cut C a b *ᵥ x) a=0
  rw [cut_mulVec C sym]
  simp [col,one,diag]

omit [DecidableEq I] in
private theorem cutRange_b (C : Matrix I I K) (sym : ∀ i j,C i j=C j i)
    (diag : ∀ i,C i i=0) (a b : I) (one : C a b=1)
    {y : I→K} (hy : y∈V (cut C a b)) : y b=0 := by
  obtain ⟨x,rfl⟩ := hy
  change (cut C a b *ᵥ x) b=0
  rw [cut_mulVec C sym]
  simp [col,one,diag,sym b a]

omit [DecidableEq I] in
private theorem toCut (C : Matrix I I K) (sym : ∀ i j,C i j=C j i) (a b : I)
    {y : I→K} (hy : y∈V C) (ya : y a=0) (yb : y b=0) : y∈V (cut C a b) := by
  obtain ⟨x,rfl⟩ := hy
  refine ⟨x,?_⟩
  change cut C a b *ᵥ x = C *ᵥ x
  rw [cut_mulVec C sym]
  have pa : (C *ᵥ x) a=0 := ya
  have pb : (C *ᵥ x) b=0 := yb
  rw [pa,pb,zero_smul,zero_smul,add_zero,sub_zero]

/-- One alternating pivot removes exactly two ranks. -/
theorem rank_cut (C : Matrix I I K) (sym : ∀ i j,C i j=C j i)
    (diag : ∀ i,C i i=0) (a b : I) (one : C a b=1) :
    C.rank = (cut C a b).rank+2 := by
  let L : (K×K) × V (cut C a b) →ₗ[K] V C :=
    { toFun := fun q => ⟨q.1.1 • col C b+q.1.2 • col C a+q.2.val,
        (V C).add_mem ((V C).add_mem ((V C).smul_mem _ (col_mem C b))
          ((V C).smul_mem _ (col_mem C a))) (cutRangeLE C sym a b q.2.property)⟩
      map_add' := by
        intro p q
        apply Subtype.ext
        change ((p.1.1+q.1.1) • col C b+(p.1.2+q.1.2) • col C a+(p.2.val+q.2.val))=_
        simp only [add_smul,Submodule.coe_add]
        abel
      map_smul' := by
        intro c p
        apply Subtype.ext
        change ((c*p.1.1) • col C b+(c*p.1.2) • col C a+c • p.2.val)=_
        simp [SemigroupAction.mul_smul,smul_add] }
  have ea (q : (K×K) × V (cut C a b)) : (L q).val a=q.1.1 := by
    change ((q.1.1 • col C b+q.1.2 • col C a)+q.2.val) a=q.1.1
    simp [col,one,diag,cutRange_a C sym diag a b one q.2.property]
  have eb (q : (K×K) × V (cut C a b)) : (L q).val b=q.1.2 := by
    change ((q.1.1 • col C b+q.1.2 • col C a)+q.2.val) b=q.1.2
    simp [col,one,diag,sym b a,cutRange_b C sym diag a b one q.2.property]
  have inj : Function.Injective L := by
    intro p q h
    have u := (ea p).symm.trans ((congrArg (fun v : V C => v.val a) h).trans (ea q))
    have v := (eb p).symm.trans ((congrArg (fun v : V C => v.val b) h).trans (eb q))
    have f := congrArg (fun v : V C => v.val) h
    change p.1.1 • col C b+p.1.2 • col C a+p.2.val =
      q.1.1 • col C b+q.1.2 • col C a+q.2.val at f
    rw [u,v] at f
    exact Prod.ext (Prod.ext u v) (Subtype.ext (add_left_cancel f))
  have sur : Function.Surjective L := by
    intro y
    let z := y.val-(y.val a • col C b+y.val b • col C a)
    have hz : z∈V C := (V C).sub_mem y.property ((V C).add_mem ((V C).smul_mem _ (col_mem C b))
      ((V C).smul_mem _ (col_mem C a)))
    have za : z a=0 := by simp [z,col,one,diag]
    have zb : z b=0 := by simp [z,col,one,diag,sym b a]
    refine ⟨((y.val a,y.val b),⟨z,toCut C sym a b hz za zb⟩),?_⟩
    apply Subtype.ext
    change y.val a • col C b+y.val b • col C a+z=y.val
    dsimp [z]
    abel
  have r := (LinearEquiv.ofBijective L ⟨inj,sur⟩).finrank_eq
  change Module.finrank K ((K×K)×V (cut C a b)) = Module.finrank K (V C) at r
  simp only [Module.finrank_prod,Module.finrank_self] at r
  change Module.finrank K (V C)=Module.finrank K (V (cut C a b))+2
  omega


private theorem sum_join {G : Type*} [AddCommMonoid G] {r : ℕ}
    (f : Fin r→G) (u v : G) :
    (∑ k : Fin (r+2), Fin.addCases f ![u,v] k) = (∑ k,f k)+u+v := by
  rw [Fin.sum_univ_add,Fin.sum_univ_two]
  simp [add_assoc]

/-- The rank is even, and the independent columns can be chosen
so that the alternating Gram matrix is exactly the second moment
of the labelled simplex in the original coordinates. -/
theorem simplex_gram (C : Matrix I I K) (sym : ∀ i j,C i j=C j i) (diag : ∀ i,C i i=0) :
    Even C.rank ∧
    ∃ v : Fin C.rank → I → K, LinearIndependent K v ∧
      (∀ k,v k∈V C) ∧
      ∀ i j, C i j=(∑ k, v k i*v k j)+(∑ k,v k i)*(∑ k,v k j) := by
  classical
  generalize he : C.rank=n
  induction n using Nat.strong_induction_on generalizing C with
  | h n ih =>
    by_cases h0 : C=0
    · subst C
      rw [Matrix.rank_zero] at he
      subst n
      exact ⟨by decide,⟨Fin.elim0,linearIndependent_empty_type,(fun i => i.elim0),by simp⟩⟩
    obtain ⟨a,b,one⟩ : ∃ a b : I, C a b=1 := by
      by_contra! h
      apply h0
      ext i j
      exact (bit (C i j)).resolve_right (h i j)
    let D := cut C a b
    let r := D.rank
    have eq : n=r+2 := he ▸ rank_cut C sym diag a b one
    obtain ⟨er,w,hw,wm,gram⟩ := ih r (by omega) D (cut_symm C sym a b)
      (cut_diag C diag a b) rfl
    subst n
    let s : I→K := ∑ k,w k
    let u := col C b
    let v := col C a
    let t : Fin (r+2)→I→K := Fin.addCases w ![s+u,s+v]
    have wa (k : Fin r) : w k a=0 := cutRange_a C sym diag a b one (wm k)
    have wb (k : Fin r) : w k b=0 := cutRange_b C sym diag a b one (wm k)
    have sa : s a=0 := by simp [s,Finset.sum_apply,wa]
    have sb : s b=0 := by simp [s,Finset.sum_apply,wb]
    have ua : (s+u) a=1 := by simp [sa,u,col,one]
    have ub : (s+u) b=0 := by simp [sb,u,col,diag]
    have va : (s+v) a=0 := by simp [sa,v,col,diag]
    have vb : (s+v) b=1 := by simp [sb,v,col,sym b a,one]
    have tm (k : Fin (r+2)) : t k∈V C := by
      refine Fin.addCases (fun i => ?_) (fun i => ?_) k
      · simpa [t] using cutRangeLE C sym a b (wm i)
      · have sm : s∈V C := Submodule.sum_mem _ fun j _ => cutRangeLE C sym a b (wm j)
        fin_cases i
        · simpa [t,u] using (V C).add_mem sm (col_mem C b)
        · simpa [t,v] using (V C).add_mem sm (col_mem C a)
    have lin : LinearIndependent K t := by
      rw [Fintype.linearIndependent_iff]
      intro c h
      have z : (∑ k : Fin r,c (Fin.castAdd 2 k) • w k) +
        (c (Fin.natAdd r 0) • (s+u)+c (Fin.natAdd r 1) • (s+v)) = 0 := by
        simpa [Fin.sum_univ_add,Fin.sum_univ_two,t] using h
      have a0 : c (Fin.natAdd r 0)=0 := by
        simpa only [Pi.add_apply,Finset.sum_apply,Pi.smul_apply,wa,smul_zero,sum_const_zero,ua,va,smul_eq_mul,mul_one,mul_zero,add_zero,zero_add,Pi.zero_apply] using congrArg (fun f : I→K => f a) z
      have b0 : c (Fin.natAdd r 1)=0 := by
        simpa only [Pi.add_apply,Finset.sum_apply,Pi.smul_apply,wb,smul_zero,sum_const_zero,ub,vb,smul_eq_mul,mul_one,mul_zero,add_zero,zero_add,Pi.zero_apply] using congrArg (fun f : I→K => f b) z
      simp only [a0,b0,zero_smul,add_zero] at z
      have lower := (Fintype.linearIndependent_iff.mp hw) (fun k => c (Fin.castAdd 2 k)) z
      intro k
      exact Fin.addCases lower (fun j => by fin_cases j <;> assumption) k
    rw [eq]
    refine ⟨er.add (by decide : Even (2:ℕ)),t,lin,tm,fun i j => ?_⟩
    have first (i : I) : (∑ k,t k i)=s i+(s+u) i+(s+v) i := by
      rw [Fin.sum_univ_add,Fin.sum_univ_two]
      simp [t,s,Finset.sum_apply,add_assoc]
    have second : (∑ k,t k i*t k j)=
        (∑ k,w k i*w k j)+(s+u) i*(s+u) j+(s+v) i*(s+v) j := by
      rw [Fin.sum_univ_add,Fin.sum_univ_two]
      simp [t,add_assoc]
    have prev : D i j=(∑ k,w k i*w k j)+s i*s j := by
      simpa only [s,Finset.sum_apply] using gram i j
    have cc : C i j = D i j + (u i*v j+v i*u j) := by
      simp only [D,cut,Matrix.sub_apply,Matrix.add_apply,vecMulVec,Matrix.of_apply,u,v]
      ring
    rw [cc,prev,first,first,second]
    simp only [Pi.add_apply]
    ring_nf
    simp only [show (2:K)=0 by decide,show (4:K)=0 by decide,show (11:K)=1 by decide,mul_zero,mul_one,add_zero]

end BinaryHyperplanes.Alternating
