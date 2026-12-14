import BiasSpectrum.PrimeShift
import Mathlib.GroupTheory.Index

/-! Exact stabilizer thresholds at every multiple of ω^(k−2). -/
namespace BiasSpectrum
open Set Filter Topology
noncomputable section

open scoped BigOperators Classical
open scoped Ordinal

variable {κ A : Type} [DecidableEq κ] [Fintype κ] [AddCommGroup A]
  {N : ℕ} [NeZero N]

variable [Fintype A] {B : Type} [AddCommGroup B] {π : A →+ B}
  {d : ℕ}

lemma prime_inside (H : AddSubgroup A) (h : Nat.card H ≠ 1) :
    ∃ K : AddSubgroup A, K ≤ H ∧ (Nat.card K).Prime := by
  obtain ⟨p,hp,hd⟩ := Nat.exists_prime_and_dvd h
  haveI : Fact p.Prime := ⟨hp⟩
  obtain ⟨x,hx⟩ := exists_prime_addOrderOf_dvd_card' p hd
  refine ⟨AddSubgroup.zmultiples x.val,AddSubgroup.zmultiples_le.mpr x.property,?_⟩
  rw [Nat.card_zmultiples,AddSubgroup.addOrderOf_coe,hx]
  exact hp

lemma relative_order (H : AddSubgroup A) (h : π.ker ≤ H) :
    Nat.card H = Nat.card π.ker * Nat.card (H.map π) := by
  have hh : 0 < H.index := Nat.pos_of_mul_pos_left (by rw [H.card_mul_index];exact Nat.card_pos :
    0 < Nat.card H * H.index)
  apply Nat.eq_of_mul_eq_mul_right hh
  rw [H.card_mul_index,mul_assoc,←AddSubgroup.relIndex_ker,AddSubgroup.relIndex_mul_index h,
    AddSubgroup.card_mul_index]

lemma quotient_length [Fintype B] (μ : Law A) (h : π.ker ≤ stabilizer μ)
    (hp : (Nat.card π.ker).Prime) :
    primeLength (Nat.card (stabilizer μ)) ≤
      primeLength (Nat.card (stabilizer (forward π μ))) + 1 := by
  rw [relative_order _ h,length_step hp Nat.card_pos]
  exact Nat.add_le_add_right (length_mono (AddSubgroup.card_dvd_of_le (forward_stabilizer π μ))
    Nat.card_pos) _

variable [Nonempty κ]

theorem laws_lower (hk : Fintype.card κ = d+2) {μ : Law A} (hμ : μ ∈ laws κ A)
    {j : ℕ} (hj : j ≤ primeLength (Nat.card (stabilizer μ))) :
    μ ∈ stage (laws κ A) (ω^(d:Rank)*j) := by
  induction j generalizing A with
  | zero => simpa using hμ
  | succ j ih =>
    obtain ⟨K,hK,hp⟩ := prime_inside (stabilizer μ) (by
      intro e;rw [e,primeLength_one] at hj;omega)
    let π := QuotientAddGroup.mk' K
    have hπ := QuotientAddGroup.mk'_surjective K
    have hn : π.ker ≤ stabilizer μ := (QuotientAddGroup.ker_mk' K).le.trans hK
    have hp' : (Nat.card π.ker).Prime := by rw [show π.ker = K from QuotientAddGroup.ker_mk' K];exact hp
    letI := Fintype.ofFinite (A ⧸ K)
    have hl := quotient_length μ hn hp'
    have hh := ih (laws_forward π hμ) (by omega)
    have h' := stage_shift (liftLaw_continuous π) (liftLaw_injective hπ)
      (prime_shift hk hπ hp') _ hh
    rw [liftLaw_stable hπ hn] at h'
    rw [show j+1=1+j from Nat.add_comm _ _,Nat.cast_add,Nat.cast_one,mul_add,mul_one]
    exact h'

theorem stabilizer_formula (h : FieldInverse κ) (hk : Fintype.card κ = d+2) (j : ℕ) :
    stage (laws κ A) (ω^(d:Rank)*j) =
      {μ ∈ laws κ A | j ≤ primeLength (Nat.card (stabilizer μ))} := by
  ext μ
  constructor
  · intro hμ
    exact ⟨stage_subset _ _ hμ,by rw [Nat.card_eq_fintype_card];exact laws_upper h hk hμ⟩
  · rintro ⟨hμ,hj⟩
    exact laws_lower hk hμ hj

#print axioms laws_lower
#print axioms stabilizer_formula

end
end BiasSpectrum
