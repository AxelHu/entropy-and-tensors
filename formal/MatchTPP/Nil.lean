import Mathlib.RingTheory.Ideal.Quotient.Defs
import Mathlib.RingTheory.Ideal.Operations
import Mathlib.Algebra.CharP.Lemmas
import Mathlib.Algebra.MonoidAlgebra.Basic
import Mathlib.Data.ZMod.Basic

/-! The augmentation-ideal argument for a general prime-power presentation. -/
noncomputable section
namespace MatchTPP
open Multiplicative

variable {R W J : Type*} [CommRing R] [AddCommGroup W] {p : ℕ} [Fact p.Prime]

lemma nil_sum (g : J → R) (a : J → ℕ) (nil : ∀ j, g j ^ (a j + 1) = 0)
    (s : Finset J) :
    (∑ j ∈ s, Ideal.span {g j}) ^ ((∑ j ∈ s, a j) + 1) = 0 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi,Finset.sum_insert hi,add_pow]
    apply Finset.sum_eq_zero
    intro n hn
    by_cases h : a i < n
    · have e : Ideal.span {g i} ^ (a i + 1) = 0 := by
        rw [Ideal.span_singleton_pow,nil]
        simp
      rw [pow_eq_zero_of_le h e,zero_mul,zero_mul]
    · rw [pow_eq_zero_of_le (by omega : (∑ j ∈ s, a j) + 1 ≤ a i + (∑ j ∈ s, a j) + 1 - n)
        ih,mul_zero,zero_mul]

lemma augmentation [CharP R p] [Fintype J] (δ : Multiplicative W →* R)
    (g : J → W) (a : J → ℕ)
    (order : ∀ j, (p^(a j)) • g j = 0)
    (gen : ∀ x : W, ∃ r : J → ℕ, ∑ t, r t • g t = x) :
    ∃ I : Ideal R, (∀ w, δ (ofAdd w) - 1 ∈ I) ∧ I ^ ((∑ j, (p ^ a j - 1)) + 1) = 0 := by
  let d := fun j => δ (ofAdd (g j)) - 1
  let I := ∑ j, Ideal.span {d j}
  have h (j : J) : d j ^ (p ^ a j - 1 + 1) = 0 := by
    have h0 : 1 ≤ p ^ a j := Nat.one_le_pow _ _ (Fact.out : p.Prime).pos
    rw [Nat.sub_add_cancel h0]
    unfold d
    rw [sub_pow_char_pow,← map_pow,← ofAdd_nsmul,order,ofAdd_zero,map_one,one_pow,sub_self]
  refine ⟨I, fun w => ?_,nil_sum d (fun j => p ^ a j - 1) h Finset.univ⟩
  have e (j : J) : Ideal.Quotient.mk I (δ (ofAdd (g j))) = 1 := by
    rw [← map_one (Ideal.Quotient.mk I),Ideal.Quotient.eq]
    have hle : Ideal.span {d j} ≤ I := by
      unfold I
      rw [Ideal.sum_eq_sup]
      exact Finset.le_sup (f:=fun i => Ideal.span {d i}) (Finset.mem_univ j)
    exact hle (Ideal.mem_span_singleton_self _)
  obtain ⟨r,rfl⟩ := gen w
  rw [← Ideal.Quotient.eq,ofAdd_sum,map_prod,map_prod]
  simp only [ofAdd_nsmul,map_pow,e,one_pow,Finset.prod_const_one,map_one]

abbrev Alg (p : ℕ) (W : Type*) [AddCommGroup W] := AddMonoidAlgebra (ZMod p) W

omit [Fact p.Prime] in
lemma charP : CharP (Alg p W) p := by
  let f : ZMod p →+* Alg p W := AddMonoidAlgebra.singleZeroRingHom
  have inj : Function.Injective f := by
    intro a b h
    have he := congrArg (fun x : Alg p W => x 0) h
    change AddMonoidAlgebra.single 0 a (0 : W) = AddMonoidAlgebra.single 0 b (0 : W) at he
    simpa using he
  constructor
  intro n
  rw [← map_natCast f,← map_zero f,inj.eq_iff,CharP.cast_eq_zero_iff (ZMod p) p]

end MatchTPP
