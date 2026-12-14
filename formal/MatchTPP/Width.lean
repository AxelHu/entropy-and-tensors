import Mathlib.Data.Sym.Card
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.Algebra.Algebra.Basic

/-! A low-degree span for products of affine units. -/
noncomputable section
namespace MatchTPP
open Submodule
variable {F R J κ : Type*} [Field F] [CommRing R] [Algebra F R] [Fintype κ]

def mon (d : κ → R) (s : Multiset κ) := (s.map d).prod

lemma units_mem (F : Type*) [Field F] [Algebra F R] (d : κ → R) (r : κ → ℕ) :
    ∏ t, (d t + 1)^r t ∈ span F (Set.range (mon d)) := by
  let S := span F (Set.range (mon d))
  have h1 : (1 : R) ∈ S := subset_span ⟨0,by simp [mon]⟩
  have ha (t : κ) (y : R) (hy : y ∈ S) : d t * y ∈ S := by
    induction hy using span_induction with
    | mem x hx =>
      obtain ⟨a,rfl⟩ := hx
      exact subset_span ⟨t ::ₘ a,by simp [mon]⟩
    | zero => rw [mul_zero];exact S.zero_mem
    | add _ _ _ _ ih ig => rw [mul_add];exact S.add_mem ih ig
    | smul c x _ ih => rw [mul_smul_comm];exact S.smul_mem c ih
  have hb : ∀ y ∈ S, (∏ t, (d t + 1)^r t) * y ∈ S := by
    apply Finset.prod_induction _ (fun x => ∀ y ∈ S,x*y ∈ S)
    · exact fun a b aa bb y hy => (mul_assoc a b y).symm ▸ aa _ (bb _ hy)
    · simp
    intro t _
    suffices ∀ n : ℕ, ∀ y ∈ S, (d t + 1)^n * y ∈ S from this _
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      intro y hy
      rw [pow_succ',mul_assoc,add_mul,one_mul]
      exact S.add_mem (ha _ _ (ih _ hy)) (ih _ hy)
  simpa using hb 1 h1

theorem width [Fintype J] (d : κ → R) (D : ℕ)
    (nil : ∀ s : Multiset κ, D < s.card → mon d s = 0) (r : J → κ → ℕ)
    (ind : LinearIndependent F (fun j => ∏ t, (d t + 1)^r j t)) :
    Fintype.card J ≤ (Fintype.card κ + D).choose D := by
  classical
  let b : Option κ → R := (Option.elim · 1 d)
  let M : Sym (Option κ) D → R := fun x => mon b x.toMultiset
  have sub : span F (Set.range (mon d)) ≤ span F (Set.range M) := by
    apply span_le.mpr
    rintro _ ⟨s,rfl⟩
    by_cases h : D < s.card
    · rw [nil _ h]
      exact zero_mem _
    refine subset_span ⟨Sym.mk (s.map some + Multiset.replicate (D-s.card) none)
        (by simp; omega),?_⟩
    simp [M,mon,b]
  have le : span F (Set.range (fun j => ∏ t, (d t + 1)^r j t)) ≤ span F (Set.range M) := by
    refine le_trans (span_le.mpr ?_) sub
    rintro _ ⟨j,rfl⟩
    exact units_mem F d (r j)
  letI := Module.Finite.span_of_finite F (Set.finite_range M)
  have h := (finrank_span_eq_card ind).symm.le.trans
    ((finrank_mono le).trans (finrank_range_le_card M))
  rw [Sym.card_sym_eq_choose,Fintype.card_option,
    show Fintype.card κ + 1 + D - 1 = Fintype.card κ + D by omega] at h
  exact h

end MatchTPP
