import BiasCompression.Annihilator
import Mathlib.Algebra.Module.CharacterModule
import LayerCriterion.Criterion

/-! A finite union bound with a separate population for each index. -/
namespace BlockDescent
open Submodule Function Finset
noncomputable section


theorem avoid {Ω ι : Type*} [Finite Ω] [Nonempty Ω] [Finite ι]
    (X : ι → Type*) [∀ i, Finite (X i)] (P : ∀ i, X i → Ω → Prop)
    {a : ℕ} (hi : Nat.card ι < a)
    (h : ∀ i x, Nat.card {ω // P i x ω} * a * Nat.card (X i) ≤ Nat.card Ω) :
    ∃ ω, ∀ i x, ¬ P i x ω := by
  classical
  letI := Fintype.ofFinite ι
  letI := fun i => Fintype.ofFinite (X i)
  let Y := fun i => Σ x, {ω // P i x ω}
  have loc (i : ι) : Nat.card (Y i) * a ≤ Nat.card Ω := by
    by_cases he : Nonempty (X i)
    · letI := he
      apply Nat.le_of_mul_le_mul_right _ (Nat.card_pos (α:=X i))
      unfold Y
      rw [Nat.card_sigma, sum_mul, sum_mul]
      refine (Finset.sum_le_card_nsmul _ _ _ (fun x _ => h i x)).trans ?_
      simp [Nat.card_eq_fintype_card, mul_comm]
    · haveI : IsEmpty (X i) := not_nonempty_iff.mp he
      simp [Y]
  by_contra! bad
  let f : (Σ i, Y i) → Ω := fun x => x.2.2.val
  have hf : Surjective f := by
    intro ω
    obtain ⟨i,x,hx⟩ := bad ω
    exact ⟨⟨i,x,ω,hx⟩,rfl⟩
  have ha : Nat.card Ω * a ≤ Nat.card ι * Nat.card Ω := by
    refine (Nat.mul_le_mul_right a (Nat.card_le_card_of_surjective f hf)).trans ?_
    rw [Nat.card_sigma, sum_mul]
    refine (Finset.sum_le_card_nsmul _ _ _ (fun i _ => loc i)).trans ?_
    simp [Nat.card_eq_fintype_card]
  rw [mul_comm (Nat.card Ω)] at ha
  exact (Nat.not_lt_of_ge (Nat.le_of_mul_le_mul_right ha Nat.card_pos)) hi

lemma account {p q m r n k c : ℕ} (hp : 0 < p) (hq : 0 < q)
    (hm : 1 < m) (he : m ^ p ≤ r ^ q) (hk : n * q ≤ k * p) :
    2 ^ c * m ^ n ≤ r ^ (k+c) := by
  have hr : 1 < r := by
    apply (Nat.pow_lt_pow_iff_left (n:=q) hq.ne').mp
    rw [one_pow]
    exact (Nat.one_lt_pow hp.ne' hm).trans_le he
  have h : m ^ n ≤ r ^ k := by
    apply (Nat.pow_le_pow_iff_left hp.ne').mp
    rw [←pow_mul, Nat.mul_comm n, pow_mul, ←pow_mul r k]
    refine (Nat.pow_le_pow_left he n).trans ?_
    rw [←pow_mul, Nat.mul_comm q n]
    exact Nat.pow_le_pow_right (by omega) hk
  rw [pow_add,mul_comm]
  exact Nat.mul_le_mul h (Nat.pow_le_pow_left hr _)

lemma card_linear {X Y : Type*} [AddCommGroup X] [Finite X] [AddCommGroup Y]
    (f : X →ₗ[ℤ] Y) : Nat.card X = Nat.card f.ker * Nat.card f.range := by
  rw [f.ker.card_eq_card_quotient_mul_card,
    Nat.card_congr f.quotKerEquivRange.toEquiv]

lemma count_kernel {X Y : Type*} [AddCommGroup X] [Finite X] [AddCommGroup Y]
    (f : X →ₗ[ℤ] Y) {a m l : ℕ} (h : a * m ≤ Nat.card f.range ^ l) :
    Nat.card {w : Fin l → X // ∀ i, f (w i) = 0} * a * m ≤ Nat.card (Fin l → X) := by
  let g (w : {w : Fin l → X // ∀ i, f (w i) = 0}) (i : Fin l) : f.ker :=
    ⟨w.val i,w.property i⟩
  have hg : Injective g := fun _ _ e => Subtype.ext (funext fun i =>
    congrArg Subtype.val (congrFun e i))
  refine (Nat.mul_le_mul_right m (Nat.mul_le_mul_right a
    (Nat.card_le_card_of_injective g hg))).trans ?_
  rw [Nat.card_fun,Nat.card_fun,Nat.card_fin,mul_assoc,card_linear f,mul_pow]
  exact Nat.mul_le_mul_left _ h

end
end BlockDescent
