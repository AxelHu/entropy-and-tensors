import BinaryHyperplanes.Parity
import Mathlib.Data.Finset.Powerset
import Mathlib.Tactic

/-! On the Boolean cube encoded by finite supports, the moments against
monomials of degree at most two distinguish functions modulo polynomials
of degree at most N-3. No assertion about the multiplication determinant
or the existence of a minimum-weight syndrome representative is used. -/

noncomputable section
open Finset

namespace BinaryHyperplanes.Syndrome

variable {I : Type*} [DecidableEq I]

def monomial (A X : Finset I) : K := if A⊆X then 1 else 0

theorem monomial_mul (A B X : Finset I) :
    monomial A X * monomial B X = monomial (A∪B) X := by
  simp only [monomial,union_subset_iff]
  by_cases hA : A⊆X <;> by_cases hB : B⊆X <;> simp [hA,hB]

/-- Parity of the number of supersets inside a face, computed by
adjoining the fixed subset to an arbitrary subset of its complement. -/
theorem sum_face (A D : Finset I) :
    (∑ X ∈ D.powerset, monomial A X) = if A=D then 1 else 0 := by
  classical
  by_cases sub : A⊆D
  · have e : D.powerset.filter (A⊆·)=(D\A).powerset.image (A∪·) := by
      ext X
      simp only [mem_filter,mem_powerset,mem_image]
      constructor
      · rintro ⟨xd,ax⟩
        exact ⟨X\A,fun i hi => mem_sdiff.mpr ⟨xd (mem_sdiff.mp hi).1,(mem_sdiff.mp hi).2⟩,
          union_sdiff_of_subset ax⟩
      · rintro ⟨Y,hy,rfl⟩
        exact ⟨union_subset sub (hy.trans sdiff_subset),subset_union_left⟩
    have inj : Set.InjOn (A∪·) (↑(D\A).powerset : Set (Finset I)) := by
      intro X x Y y h
      have hx : X⊆D\A := mem_powerset.mp x
      have hy : Y⊆D\A := mem_powerset.mp y
      ext i
      have yes := congrArg (fun t : Finset I => i∈t) h
      constructor
      · intro xi
        have ai := (mem_sdiff.mp (hx xi)).2
        exact (mem_union.mp (yes.mp (mem_union_right A xi))).resolve_left ai
      · intro yi
        have ai := (mem_sdiff.mp (hy yi)).2
        exact (mem_union.mp (yes.mpr (mem_union_right A yi))).resolve_left ai
    rw [show (∑ X ∈ D.powerset, monomial A X) =
       ((D.powerset.filter (A⊆·)).card:K) from Finset.sum_boole _ _, e,
      card_image_of_injOn inj,card_powerset,Nat.cast_pow]
    by_cases h : A=D
    · subst A
      simp
    · have ne : D\A≠∅ := fun z => h (le_antisymm sub (sdiff_eq_empty_iff_subset.mp z))
      have pos : 0<(D\A).card := card_pos.mpr (nonempty_iff_ne_empty.mpr ne)
      rw [if_neg h,show ((2:ℕ):K)=0 from ZMod.natCast_self _,zero_pow pos.ne']
  · have n : A≠D := fun e => sub (e ▸ Subset.rfl)
    rw [if_neg n]
    exact sum_eq_zero fun X hx => if_neg (fun h => sub (h.trans (mem_powerset.mp hx)))

variable [Fintype I]

def coefficients (f : Finset I→K) (A : Finset I) : K :=
  ∑ X ∈ A.powerset,f X

def evaluate (c : Finset I→K) (X : Finset I) : K :=
  ∑ A : Finset I,c A*monomial A X

def moment (f : Finset I→K) (A : Finset I) : K :=
  ∑ X : Finset I,f X*monomial A X

theorem moment_evaluate (c : Finset I→K) (A : Finset I) :
    moment (evaluate c) A = ∑ J ∈ univ.filter (fun J : Finset I => J∪A=univ), c J := by
  classical
  have eq : (univ : Finset I).powerset = (univ : Finset (Finset I)) := by
    ext; simp
  unfold moment evaluate
  simp_rw [sum_mul,mul_assoc,monomial_mul]
  rw [sum_comm]
  simp_rw [←mul_sum,←eq,sum_face,mul_ite,mul_one,mul_zero]
  exact (sum_filter _ _).symm

/-- The coefficients of functions of degree bounded by N−3 have zero
moments against all test monomials of degree at most two. -/
theorem low_degree_zero_syndrome (c : Finset I→K) (N3 : 3≤Fintype.card I)
    (h : ∀ J : Finset I, Fintype.card I-3<J.card → c J=0)
    (A : Finset I) (ha : A.card≤2) : moment (evaluate c) A=0 := by
  rw [moment_evaluate]
  apply sum_eq_zero
  intro J hj
  have eq := (mem_filter.mp hj).2
  have le := card_union_le (s:=J) (t:=A)
  rw [eq,card_univ] at le
  exact h J (by omega)


private theorem sum_weight_face (f : Finset I→K) (A : Finset I) :
    (∑ X : Finset I, f X*monomial X A) = ∑ X∈A.powerset,f X := by
  classical
  simp only [monomial,mul_ite,mul_one,mul_zero]
  rw [←sum_filter]
  congr 1
  ext X
  simp

theorem evaluate_coefficients (f : Finset I→K) (X : Finset I) :
    evaluate (coefficients f) X=f X := by
  have h (A : Finset I) : coefficients f A=∑ T : Finset I,f T*monomial T A :=
    (sum_weight_face f A).symm
  unfold evaluate
  simp_rw [h,sum_mul,mul_assoc]
  rw [sum_comm]
  simp_rw [←mul_sum,sum_weight_face (monomial _) X,sum_face,mul_ite,mul_one,mul_zero]
  simp

theorem syndrome_detects_high_degree (f : Finset I→K) (N3 : 3≤Fintype.card I)
    (h : ∀ A : Finset I,A.card≤2 → moment f A=0) :
    ∀ J : Finset I, Fintype.card I-3<J.card → coefficients f J=0 := by
  classical
  by_contra! no
  let S := univ.filter (fun J : Finset I => Fintype.card I-3<J.card ∧ coefficients f J≠0)
  obtain ⟨Jmax,hm,hmax⟩ := exists_max_image S Finset.card
    (let ⟨J,hJ,hne⟩ := no; ⟨J,mem_filter.mpr ⟨mem_univ _,hJ,hne⟩⟩)
  have hd := (mem_filter.mp hm).2.1
  have hne := (mem_filter.mp hm).2.2
  let A := univ\Jmax
  have hA : A.card≤2 := by
    dsimp [A]
    rw [card_sdiff_of_subset (subset_univ _),card_univ]
    omega
  have sum : ∑ T∈univ.filter (fun T : Finset I => T∪A=univ), coefficients f T=0 := by
    rw [←moment_evaluate,show evaluate (coefficients f)=f from funext (evaluate_coefficients f)]
    exact h A hA
  have jq : Jmax∪A=univ := union_sdiff_of_subset (subset_univ _)
  rw [sum_eq_single_of_mem Jmax (mem_filter.mpr ⟨mem_univ _,jq⟩)] at sum
  · exact hne sum
  intro X hx eq
  have subsetJ : Jmax⊆X := by
    intro i hi
    have q : i∈X∪A := by rw [(mem_filter.mp hx).2]; exact mem_univ _
    exact (mem_union.mp q).resolve_right (fun hz => (mem_sdiff.mp hz).2 hi)
  have ss : Jmax⊂X := Finset.ssubset_iff_subset_ne.mpr ⟨subsetJ,Ne.symm eq⟩
  have lt := card_lt_card ss
  by_contra cX
  have Xmem : X∈S := mem_filter.mpr ⟨mem_univ _,hd.trans lt,cX⟩
  exact lt.not_ge (hmax X Xmem)

/-- Equality of second-order moments with zero is equivalent to vanishing
of all coefficients above Reed–Muller order N-3. -/
theorem reed_muller_iff_zero_syndrome (f : Finset I→K) (N3 : 3≤Fintype.card I) :
    (∀ A : Finset I,A.card≤2 → moment f A=0) ↔
    (∀ J : Finset I,Fintype.card I-3<J.card → coefficients f J=0) := by
  constructor
  · exact syndrome_detects_high_degree f N3
  · intro h A hA
    simpa only [show evaluate (coefficients f)=f from funext (evaluate_coefficients f)] using
      low_degree_zero_syndrome (coefficients f) N3 h A hA


/-- The Boolean syndrome separates exactly the cosets of the specified
Reed–Muller code, in both directions. -/
theorem same_syndrome_iff (f g : Finset I→K) (N3 : 3≤Fintype.card I) :
    (∀ A : Finset I,A.card≤2 → moment f A=moment g A) ↔
    (∀ J : Finset I,Fintype.card I-3<J.card →
      coefficients (fun X => f X-g X) J=0) := by
  rw [←reed_muller_iff_zero_syndrome _ N3]
  have h (A : Finset I) :
      moment (fun X => f X-g X) A=moment f A-moment g A := by
    simp only [moment,sub_mul,Finset.sum_sub_distrib]
  simp only [h,sub_eq_zero]


section Simplex

variable {J X : Type*} [Fintype J]

/-- The r+2 labelled points used for the upper-bound witness in
Section 5. Distinctness and the relevant alternating Gram
factorization are separate geometric statements. -/
def simplexPoint (p : X→K) (v : J→X→K) : Option (Option J)→(X→K)×K
  | none => (p,1)
  | some none => (p+∑ j,v j,0)
  | some (some j) => (p+v j,0)

theorem simplex_moments (p : X→K) (v : J→X→K) (even : ∑ _j : J,(1:K)=0) :
    (∑ _k : Option (Option J),(1:K))=0 ∧
    (∑ k : Option (Option J),(simplexPoint p v k).2)=1 ∧
    (∀ x, (∑ k : Option (Option J),(simplexPoint p v k).1 x)=0) ∧
    (∀ x, (∑ k : Option (Option J),(simplexPoint p v k).2*(simplexPoint p v k).1 x)=p x) ∧
    ∀ x y, (∑ k : Option (Option J),(simplexPoint p v k).1 x*(simplexPoint p v k).1 y) =
      (∑ j : J, v j x*v j y)+(∑ j : J,v j x)*(∑ j : J,v j y) := by
  have const (a : K) : (∑ _j : J,a)=0 := by
    calc
      _ = ∑ _j : J,(1:K)*a := by simp
      _ = _ := by rw [←sum_mul,even,zero_mul]
  simp only [Fintype.sum_option,simplexPoint,Pi.add_apply,sum_apply]
  refine ⟨?_,?_,?_,?_,?_⟩
  · rw [even,add_zero,twice]
  · simp only [const,add_zero]
  · intro x
    rw [sum_add_distrib,const,zero_add]
    calc
      _ = (p x+p x)+((∑ j,v j x)+(∑ j,v j x)) := by ring
      _ = 0 := by rw [twice,twice,zero_add]
  · intro x
    simp only [one_mul,zero_mul,sum_const_zero,add_zero]
  · intro x y
    simp_rw [add_mul,mul_add]
    rw [sum_add_distrib,sum_add_distrib,sum_add_distrib,const,←sum_mul,←mul_sum,zero_add]
    ring_nf
    simp [show (2:K)=0 by decide]

end Simplex

end BinaryHyperplanes.Syndrome
