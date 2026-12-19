import BinaryHyperplanes.Alternating
import Mathlib.Tactic

/-! Combine the lower support bound and the explicit simplex
representative. Coordinates are finite supports: the transverse
coordinate is none, and original coordinates are some i. -/

noncomputable section
open Finset Matrix

namespace BinaryHyperplanes.Syndrome

variable {I : Type*} [Fintype I] [DecidableEq I]

def atBit (A : Finset (Option I)) (i : Option I) : K := if i∈A then 1 else 0

def pointBit (x : (I→K)×K) : Option I→K
  | none => x.2
  | some i => x.1 i

def fromPoint (x : (I→K)×K) : Finset (Option I) :=
  univ.filter (fun i => pointBit x i = 1)

theorem fromPoint_atBit (x : (I→K)×K) (i : Option I) :
    atBit (fromPoint x) i=pointBit x i := by
  rcases bit (pointBit x i) with h|h <;> simp [atBit,fromPoint,h]

theorem fromPoint_injective : Function.Injective (fromPoint : ((I→K)×K) → _) := by
  intro x y eq
  have j (i : Option I) := congrArg (fun A => atBit A i) eq
  simp only [fromPoint_atBit] at j
  exact Prod.ext (funext (fun i => j (some i))) (j none)

def support (f : Finset (Option I)→K) : Finset (Finset (Option I)) :=
  univ.filter fun X => f X=1

def word (S : Finset (Finset (Option I))) : Finset (Option I)→K :=
  fun X => if X∈S then 1 else 0

theorem word_support (f : Finset (Option I)→K) : word (support f) = f := by
  ext X
  rcases bit (f X) with h|h <;> simp [word,support,h]

theorem support_word (S : Finset (Finset (Option I))) : support (word S)=S := by
  ext X
  by_cases hx : X∈S <;> simp [support,word,hx]

theorem sum_word (S : Finset (Finset (Option I))) (m : Finset (Option I)→K) :
    (∑ X, word S X*m X)=∑ X∈S,m X := by
  simp only [word,ite_mul,one_mul,zero_mul,←sum_filter,filter_mem_eq_inter,univ_inter]

theorem sum_support (f : Finset (Option I)→K) (m : Finset (Option I)→K) :
    (∑ X,f X*m X)=∑ X∈support f,m X := by rw [←sum_word (support f) m,word_support]

omit [Fintype I] in
theorem mono_single (A : Finset (Option I)) (i : Option I) :
    monomial {i} A=atBit A i := by simp [monomial,atBit]

omit [Fintype I] in
theorem mono_pair (A : Finset (Option I)) (i j : Option I) :
    monomial {i,j} A=atBit A i*atBit A j := by
  rw [←mono_single,←mono_single,monomial_mul]
  congr 1

structure Stats (f : Finset (Option I)→K) (C : Matrix I I K) (p : I→K) : Prop where
  const : (∑ X,f X)=0
  transverse : (∑ X,f X*atBit X none)=1
  diagonal : ∀ i, (∑ X,f X*atBit X (some i))=0
  mixed : ∀ i, (∑ X,f X*atBit X none*atBit X (some i))=p i
  second : ∀ i j, (∑ X,f X*atBit X (some i)*atBit X (some j))=C i j

theorem stats_same {f g : Finset (Option I)→K} {C : Matrix I I K} {p : I→K}
    (h : Stats f C p) (h' : Stats g C p) :
    ∀ A : Finset (Option I), A.card≤2 → moment f A=moment g A := by
  intro A ha
  have case : A.card=0 ∨ A.card=1 ∨ A.card=2 := by omega
  rcases case with e|e|e
  · rw [card_eq_zero.mp e]
    simpa [moment,monomial] using h.const.trans h'.const.symm
  · obtain ⟨i,rfl⟩ := card_eq_one.mp e
    simp only [moment,mono_single]
    cases i with
    | none => exact h.transverse.trans h'.transverse.symm
    | some i => exact (h.diagonal i).trans (h'.diagonal i).symm
  · obtain ⟨i,j,ne,rfl⟩ := card_eq_two.mp e
    simp only [moment,mono_pair,←mul_assoc]
    cases i with
    | none =>
      cases j with
      | none => exact (ne rfl).elim
      | some j => exact (h.mixed j).trans (h'.mixed j).symm
    | some i =>
      cases j with
      | none =>
        simpa only [mul_right_comm] using (h.mixed i).trans (h'.mixed i).symm
      | some j => exact (h.second i j).trans (h'.second i j).symm

theorem stats_transfer {f g : Finset (Option I)→K} {C : Matrix I I K} {p : I→K}
    (h : Stats f C p)
    (he : ∀ A : Finset (Option I), A.card≤2 → moment f A=moment g A) :
    Stats g C p := by
  constructor
  · have e := he ∅ (by simp)
    simpa [moment,monomial,h.const] using e.symm
  · have e := he {none} (by simp)
    simpa [moment,mono_single,h.transverse] using e.symm
  · intro i
    have e := he {some i} (by simp)
    simpa [moment,mono_single,h.diagonal] using e.symm
  · intro i
    have e := he {none,some i} (by simp)
    simpa [moment,mono_pair,←mul_assoc,h.mixed] using e.symm
  · intro i j
    have le : ({some i,some j}:Finset (Option I)).card≤2 :=
      card_insert_le _ _ |>.trans (by simp)
    have e := he {some i,some j} le
    simpa [moment,mono_pair,←mul_assoc,h.second] using e.symm

theorem weight_from_stats {f : Finset (Option I)→K} {C : Matrix I I K} {p : I→K}
    (h : Stats f C p) (pos : 0<C.rank) (even : Even C.rank) :
    C.rank+2≤(support f).card := by
  apply even_weight_lower (fun X i => atBit X (some i)) (support f)
  · intro i
    rw [←sum_support]
    exact h.diagonal i
  · rw [even_iff_two_dvd]
    apply (CharP.cast_eq_zero_iff K 2 _).mp
    have k := sum_support f (fun _ => 1)
    simp [h.const] at k
    exact k.symm
  · exact pos
  · exact even
  · intro i j
    rw [←sum_support]
    simpa only [←mul_assoc] using (h.second i j).symm


/-- Every legal second syndrome admits the precise r+2 representative. -/
theorem simplex_word (C : Matrix I I K) (p : I→K) (sym : ∀ i j, C i j=C j i)
    (diag : ∀ i,C i i=0) (pos : 0<C.rank) :
    ∃ f : Finset (Option I)→K, Stats f C p ∧ (support f).card=C.rank+2 := by
  classical
  obtain ⟨er,v,hv,_,gram⟩ := Alternating.simplex_gram C sym diag
  have r2 : 2≤C.rank := by
    obtain ⟨k,hk⟩ := er
    omega
  letI : Nontrivial (Fin C.rank) := ⟨⟨⟨0,by omega⟩,⟨1,by omega⟩,
    fun eq => (by decide : (0:ℕ)≠1) (congrArg Fin.val eq)⟩⟩
  let e (i : Option (Option (Fin C.rank))) := fromPoint (simplexPoint p v i)
  have inj : Function.Injective e := fromPoint_injective.comp (simplex_injective p v hv)
  let S := univ.image e
  have sum (m : Finset (Option I) → K) :
      (∑ X, word S X*m X)=∑ i : Option (Option (Fin C.rank)),m (e i) := by
    rw [sum_word]
    exact sum_image (fun _ _ _ _ h => inj h)
  have n : (∑ _ : Fin C.rank,(1:K))=0 := by
    simp only [sum_const,Fintype.card_fin,card_univ,nsmul_one]
    apply (CharP.cast_eq_zero_iff K 2 _).mpr
    exact even_iff_two_dvd.mp er
  obtain ⟨c,t,u,tu,uu⟩ := simplex_moments p v n
  refine ⟨word S,⟨?_,?_,?_,?_,?_⟩,?_⟩
  · simpa using (sum (fun _ => 1)).trans c
  · rw [sum]
    simpa only [e,fromPoint_atBit,pointBit] using t
  · intro i
    rw [sum]
    simpa only [e ,fromPoint_atBit,pointBit] using u i
  · intro i
    simp_rw [mul_assoc]
    rw [sum]
    simpa only [e,fromPoint_atBit,pointBit] using tu i
  · intro i j
    simp_rw [mul_assoc]
    rw [sum]
    simpa only [e ,fromPoint_atBit,pointBit] using (uu i j).trans (gram i j).symm
  · rw [support_word,show S=univ.image e from rfl,card_image_of_injective _ inj]
    simp

def ReedMuller (g : Finset (Option I)→K) : Prop :=
  ∀ J : Finset (Option I),Fintype.card (Option I)-3<J.card → coefficients g J=0

def hamming (f g : Finset (Option I)→K) : ℕ := (support fun X => f X-g X).card

/-- Actual minimum of Hamming distance to RM(N−3,N), not just
an inequality or a candidate support. -/
theorem exact_distance (f : Finset (Option I)→K) (C : Matrix I I K) (p : I→K)
    (N3 : 3≤Fintype.card (Option I)) (h : Stats f C p)
    (sym : ∀ i j,C i j=C j i) (diag : ∀ i,C i i=0) (pos : 0<C.rank) :
    (∃ g, ReedMuller g ∧ hamming f g=C.rank+2) ∧
    ∀ g, ReedMuller g → C.rank+2≤hamming f g := by
  obtain ⟨w,hw,wt⟩ := simplex_word C p sym diag pos
  have er := (Alternating.simplex_gram C sym diag).1
  constructor
  · let g := fun X => f X-w X
    have hg : ReedMuller g := (same_syndrome_iff f w N3).mp (stats_same h hw)
    refine ⟨g,hg,?_⟩
    have e : (fun X => f X-g X)=w := by funext X; simp [g]
    rwa [hamming,e]
  · intro g hg
    let w' := fun X => f X-g X
    have e : (fun X => f X-w' X)=g := by funext X; simp [w']
    have same := (same_syndrome_iff f w' N3).mpr (e ▸ hg)
    exact weight_from_stats (stats_transfer h same) pos er

end BinaryHyperplanes.Syndrome
