import PolynomialSpectrum.Chart
import PolynomialSpectrum.Affine

/-! Each full ordinal block costs a prime factor of the translation stabilizer. -/
noncomputable section
namespace PolynomialSpectrum
open BiasSpectrum Set Filter Topology
open scoped BigOperators Classical Ordinal


variable {d : ℕ} {A : Type} [AddCommGroup A] [Fintype A] {μ : Law A}

def Ends (d : ℕ) : Prop :=
  ∀ (A : Type) [AddCommGroup A] [Fintype A], stage (cloud (d+1) A) (ω^(d:Rank)) = ∅

theorem length_bound (ih : Ends d) {j : ℕ}
    (hm : μ ∈ stage (cloud (d+2) A) (ω^(d:Rank)*j)) : j ≤ height μ := by
  induction j generalizing μ with
  | zero => exact Nat.zero_le _
  | succ j hj =>
    by_contra! he
    haveI : NeZero (Fintype.card A) := ⟨Fintype.card_ne_zero⟩
    obtain ⟨B,O,_,ho,hmO,h⟩ := chart_at d μ
      (fun a : A => (show Fintype.card A • a = 0 from card_nsmul_eq_zero))
    have hh : O ∩ stage (cloud (d+2) A) (ω^(d:Rank)*j) ⊆ reads (d+1) A B.obj := by
      rintro ν ⟨hz,hn⟩
      exact h _ (stage_subset _ _ hn) hz ((Nat.le_of_lt_succ he).trans (hj hn))
    rw [Nat.cast_succ,mul_add_one] at hm
    have h' := stage_neighborhood ho hh _ ⟨hmO,stage_add _ _ hm⟩
    rw [reads_stage _ _ _ (ih B.obj)] at h'
    exact h'

theorem ends (d : ℕ) : Ends d := by
  induction d with
  | zero =>
    intro A _ _
    simp only [Nat.zero_add,Nat.cast_zero,Ordinal.opow_zero,cloud_one]
    exact finite_derivative (affine_finite A)
  | succ d ih =>
    intro A _ _
    apply subset_empty_iff.mp
    intro μ hμ
    rw [Ordinal.natCast_succ] at hμ
    let k := primeLength (Nat.card A) + 1
    have h : ω^(d:Rank) * k < ω^Order.succ (d:Rank) := by
      apply Ordinal.lt_omega0_opow_succ.mpr
      refine ⟨k+1,?_⟩
      rw [Nat.cast_succ k,mul_add_one]
      exact lt_add_of_pos_right _ (Ordinal.opow_pos _ Ordinal.omega0_pos)
    have he := length_bound ih (j:=k) (stage_anti h.le hμ)
    exact (Nat.not_succ_le_self _) (he.trans (height_le μ))

theorem stabilizer_upper {j : ℕ}
    (hm : μ ∈ stage (cloud (d+2) A) (ω^(d:Rank)*j)) :
    j ≤ primeLength (Nat.card (stabilizer μ)) := length_bound (ends d) hm

theorem faithful_vanish {χ : AddChar A ℂ} (hi : Function.Injective χ)
    (hm : μ ∈ stage (cloud (d+2) A) (ω^(d:Rank))) : μ χ = 0 := by
  by_contra hn
  have he : stabilizer μ = ⊥ := by
    apply eq_bot_iff.mpr
    intro x hx
    exact hi ((hx χ hn).trans χ.map_zero_eq_one.symm)
  have hh := stabilizer_upper (μ:=μ) (j:=1) (d:=d) (by simpa using hm)
  rw [he] at hh
  simp at hh

#print axioms stabilizer_upper

end PolynomialSpectrum
