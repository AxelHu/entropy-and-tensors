import PolynomialSpectrum.Period

/-! Positive mass at zero forces all outputs to have uniformly bounded exponent. -/
noncomputable section
namespace PolynomialSpectrum
open BiasSpectrum Set Filter Topology
open scoped BigOperators Classical Ordinal


def orderBound : ℕ → ℝ → ℕ
  | 0, _ => 1
  | d+1, ε => (⌊2/ε^2⌋₊).factorial^(d+1) * orderBound d (ε^2/2)

lemma orderBound_pos (d : ℕ) (ε : ℝ) : 0 < orderBound d ε := by
  induction d generalizing ε with
  | zero => simp [orderBound]
  | succ d ih =>
    rw [orderBound]
    exact Nat.mul_pos (pow_pos (Nat.factorial_pos _) _) (ih _)

variable {A X : Type} [AddCommGroup X] [AddCommGroup A] [Fintype X]
  {P : X → A} {d : ℕ} {ε : ℝ}

theorem exponent (hp : Poly d P) (he : 0 < ε) (h : ε ≤ mass P) :
    ∀ x, orderBound d ε • P x = 0 := by
  induction d generalizing P ε with
  | zero =>
    rw [Poly] at hp
    obtain ⟨y,hy⟩ := mass_hit (he.trans_le h)
    intro x
    rw [hp x y,hy,smul_zero]
  | succ d ih =>
    let M := orderBound d (ε^2/2)
    let Q (x : X) := M • P x
    let S := periods Q
    let k := (⌊2/ε^2⌋₊).factorial
    have hv (t : X) (ht : ε^2/2 ≤ mass (diff P t)) : t ∈ S := by
      intro x
      have h₀ := ih (poly_succ.mp hp t) (by positivity) ht x
      rw [diff,smul_sub,sub_eq_zero] at h₀
      exact h₀
    have hl := many_sections S (fun t => mass (diff P t)) (sq_pos_of_pos he)
      ((pow_le_pow_left₀ he.le h 2).trans (mass_diff P)) (fun _ => mass_le _) hv
    have hs (x : X) : k • x ∈ periods Q := by
      have hs' : 0 < S.index := Nat.pos_of_mul_pos_left
        (by rw [S.card_mul_index];exact Nat.card_pos : 0 < Nat.card S * S.index)
      obtain ⟨a,e⟩ := Nat.dvd_factorial hs' hl
      change k • x ∈ S
      rw [show k = _ from e,mul_comm,mul_smul]
      exact S.nsmul_mem (S.nsmul_index_mem x) a
    obtain ⟨y,hy⟩ := mass_hit (he.trans_le h)
    intro x
    rw [orderBound,mul_smul]
    have hq := Periodic.kills (hp.scale M) hs x y
    rw [hy,smul_zero,smul_zero] at hq
    exact hq

#print axioms exponent

end PolynomialSpectrum
