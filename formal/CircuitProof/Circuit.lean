import CircuitProof.Redirect
import CircuitProof.Mirror

/-! Classification, necessity: all colours on a single binary circuit. -/
open MarkedComplexity MarkedComplexity.Deduction
open Finset
namespace CircuitProof
noncomputable section
open scoped Classical

variable {O D E H : Datum} {a : Track O D} {γ : Track D E}

theorem propagate (h : Proves γ) (ha : Good a) : Good (comp a γ) := by
  induction h with
  | morph hm => exact redirect hm ha
  | cs _ s => exact duplicate s ha
  | trans _ _ ih ik => exact splice (ik (ih ha))
  | forget _ sub ih =>
    apply (ih ha).forget
    rintro k c _ ⟨i,p,q,w,u,rfl⟩
    exact ⟨i,p,q,w,sub _ _ _ u,rfl⟩

abbrev circ (C : Type) [Fintype C] : Datum where
  X := {x : C → F // ∑ i, x i = 0}
  I := C
  W _ := F
  r i x := x.val i

variable {C J : Type} [Fintype C] [Fintype J]

def paint (f : J → C) (b : J → Bool) : Track (circ C) (circ J) :=
  fun j c p ↦ f j = c ∧ b j = p

theorem controls {δ : Track (circ C) D} (h : Proves δ) : Good δ := by
  have base : Good (paint (id : C → C) (fun _ ↦ false)) := by
    refine ⟨Unit,inferInstance,fun _ ↦ Set.univ,
      fun _ _ _ _ ↦ ⟨(),Set.mem_univ _,fun _ _ ↦ rfl⟩,fun _ ↦ ?_⟩
    refine ⟨fun _ z ↦ z,fun x y ↦ x.property.trans y.property.symm,
      fun i d p _ ↦ ⟨rfl,fun z ↦ (if_pos (Set.mem_univ _)).symm⟩,
      fun _ ↦ ⟨id,false,fun i d p hd _ ↦ ⟨hd.1,hd.2.symm⟩,?_⟩⟩
    exact fun i hi ↦ (hi i rfl).elim
  apply (propagate h base).forget
  exact fun j c p hp ↦ ⟨c,false,p,⟨rfl,rfl⟩,hp,(Bool.false_xor p).symm⟩

def point (j : J) (k : J) : F := if k = j then 1 else 0

def two (j k : J) : (circ J).X := ⟨fun i ↦ point j i + point k i,by
  simp [sum_add_distrib,point,add_self]⟩

theorem full {s : Set J} {j : J} (hj : j ∈ s)
    (eq : ∀ x y : (circ J).X,
      (∑ i : J, if i ∈ s then x.val i else 0) =
      ∑ i : J, if i ∈ s then y.val i else 0) (k : J) : k ∈ s := by
  by_contra hk
  have e := eq (two j k) ⟨fun _ ↦ 0,by simp⟩
  simp only [two,← sum_filter] at e
  rw [sum_add_distrib] at e
  simp [point,hj,hk] at e

theorem necessary {f : J → C} {b : J → Bool}
    (onto : Function.Surjective f) (h : Proves (paint f b)) :
    Function.Injective f ∧ ∀ j k, b j = b k := by
  by_cases ne : Nonempty J
  · obtain ⟨j⟩ := ne
    obtain ⟨K,fin,S,U,w⟩ := controls h
    obtain ⟨k,hj,_⟩ := U j (f j) (b j) ⟨rfl,rfl⟩
    let s := S k
    obtain ⟨g,e,tr,pr⟩ := w k
    have ee : ∀ i : J, ∀ y : F, g i y = if i ∈ s then y else 0 := by
      intro i
      obtain ⟨eq,t⟩ := tr i (f i) (b i) ⟨rfl,rfl⟩
      exact t
    have active : ∀ k : J, k ∈ s := by
      apply full hj
      intro x y
      exact (sum_congr rfl fun i _ ↦ (ee i (x.val i)).symm).trans
        ((e x y).trans (sum_congr rfl fun i _ ↦ ee i (y.val i)))
    have rich : Rich (paint f b) s := by
      intro c
      obtain ⟨i,hi⟩ := onto c
      exact ⟨i,b i,⟨hi,rfl⟩,active i⟩
    obtain ⟨idx,r,one,_⟩ := pr rich
    have only : ∀ i : J, i = idx (f i) ∧ b i = r :=
      fun i ↦ one i (f i) (b i) ⟨rfl,rfl⟩ (active i)
    refine ⟨fun {i k} hik ↦ ?_,fun i k ↦ (only i).2.trans (only k).2.symm⟩
    exact (only i).1.trans ((congrArg idx hik).trans (only k).1.symm)
  · exact ⟨fun {i} ↦ (ne ⟨i⟩).elim,fun i ↦ (ne ⟨i⟩).elim⟩

end
end CircuitProof
