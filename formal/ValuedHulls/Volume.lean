import ValuedHulls.Slots
import Mathlib.LinearAlgebra.Matrix.Adjugate

/-! Volumes of labelled columns and updates of a single column. -/
noncomputable section
namespace ValuedHulls
open Finset Fintype
open scoped BigOperators Classical

variable {E R I C : Type*}

def array (w : E → E → R) : Matrix E E R := Matrix.of fun i j => w j i

@[simp] lemma array_apply (w : E → E → R) (i j : E) : array w i j = w j i := rfl

variable [Fintype E] [DecidableEq E] [CommRing R] [DecidableEq C] [DecidableEq I]

def volume (w : E → E → R) := (array w).det

lemma expand (w : E → E → R) (j : E) (a b : E → R) (he : w j = a + b) :
    volume w = volume (Function.update w j a) + volume (Function.update w j b) := by
  have hu (y : E → R) : array (Function.update w j y) = (array w).updateCol j y := by
    ext i k
    by_cases e : k = j
    · subst k
      simp
    simp [e]
  unfold volume
  rw [hu,hu,← Matrix.det_updateCol_add,← he]
  congr 1
  ext i k
  by_cases e : k = j
  · subst k
    simp
  simp [Matrix.updateCol_ne e]

def tag (c : C) (v : I → R) (a : C × I) := if a.1 = c then v a.2 else 0

def paint (v : C × I → I → R) (σ : C × I → C) (x : C × I) := tag (σ x) (v x)

variable [Fintype C] [Fintype I]

lemma hits (w : C × I → C × I → R) (h : volume w ≠ 0) :
    ∃ π : Equiv.Perm (C × I), ∀ x, w x (π x) ≠ 0 := by
  rw [volume,Matrix.det_apply'] at h
  obtain ⟨π,_,hπ⟩ := exists_ne_zero_of_sum_ne_zero h
  refine ⟨π,?_⟩
  intro x hx
  apply hπ
  rw [prod_eq_zero (f:=fun i => array w (π i) i) (mem_univ x) (show array w (π x) x = 0 from hx),mul_zero]

lemma paint_balanced (v : C × I → I → R) {σ : C × I → C}
    (h : volume (paint v σ) ≠ 0) : Balanced (Fintype.card I) σ := by
  obtain ⟨π,hπ⟩ := hits _ h
  have hl (x) : (π x).1 = σ x := by
    by_contra hn
    exact hπ x (if_neg hn)
  intro c
  have he : slots σ c = univ.image (fun j : I => π.symm (c,j)) := by
    ext x
    rw [mem_slots,← hl,mem_image]
    constructor
    · intro hx
      exact ⟨(π x).2,mem_univ _,by rw [← hx]; simp⟩
    · rintro ⟨j,_,rfl⟩
      simp
  rw [he,card_image_of_injective _ (fun _ _ h' => (Prod.mk.inj (π.symm.injective h')).2),
      card_univ]

lemma overload (w : C × I → C × I → R) (b : C) (s : Finset (C × I))
    (hs : Fintype.card I < #s)
    (hb : ∀ x ∈ s, ∀ i : C × I, i.1 ≠ b → w x i = 0) : volume w = 0 := by
  by_contra hn
  obtain ⟨π,hπ⟩ := hits _ hn
  have eq (x) (hx : x ∈ s) : (π x).1 = b := by
    by_contra h
    exact hπ x (hb _ hx _ h)
  have hinj : Set.InjOn (fun x => (π x).2) s := by
    intro x hx y hy h
    exact π.injective (Prod.ext ((eq x hx).trans (eq y hy).symm) h)
  have h := card_le_univ (s.image (fun x => (π x).2))
  rw [card_image_iff.mpr hinj] at h
  exact hs.not_ge h

end ValuedHulls
