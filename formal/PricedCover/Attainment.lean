import PricedCover.Frame
import PricedCover.Budget

/-! In four or more slots an actual single tensor attains the
fixed-exponent constant. -/
namespace PricedCover
open Finset Function LocalDecoder
noncomputable section
variable {p m : ℕ} {I V : Type}

variable [Fintype I] [DecidableEq I] [Nonempty I] [NeZero p] {r n : ℕ}

omit [Nonempty I] [NeZero p] [DecidableEq I] in
lemma large_payroll [Fintype V] (c : (I → V) → ℕ) (p m : ℕ)
    (hk : 4 ≤ Fintype.card I) :
    ∃ Q : ℕ, 0 < Q ∧ Q * 2 * toll Q p m c < Q ^ Fintype.card I := by
  let A := Nat.card (Family I) * 2
  let B := Fintype.card I * p * (m * Fintype.card V)^2
  let Q := 2 * (A+B) + 1
  have pos : 0 < Q := Nat.succ_pos _
  have ub : toll Q p m c ≤ (A+B)*Q^2 := by
    unfold toll
    rw [Fintype.card_prod,Fintype.card_fin,←mul_assoc m,mul_pow,←mul_assoc,add_mul]
    exact Nat.add_le_add (Nat.le_mul_of_pos_right _ (by positivity)) le_rfl
  refine ⟨Q,pos,?_⟩
  calc
    _ ≤ Q * 2 * ((A+B)*Q^2) := Nat.mul_le_mul_left _ ub
    _ = (2 * (A+B)) * Q^3 := by ring
    _ < Q * Q^3 := Nat.mul_lt_mul_of_pos_right (Nat.lt_succ_self _) (by positivity)
    _ = Q^4 := by ring
    _ ≤ _ := Nat.pow_le_pow_right pos hk

theorem attained_gap (hp : p.Prime) (hk : 4 ≤ Fintype.card I)
    (hm : m = Fintype.card I * n + r + 1) (hr : r ≤ Fintype.card I) :
    ∃ (Q N : ℕ) (T : Data p m I (Fin N × Fin Q) → Cyc p m) (b : I → ℕ),
      0 < Q ∧ DataMulti T ∧ Fits T (together I) (fun i => p^(b i)) ∧
      2 * (∑ i, b i) = Q*(Fintype.card I * ((n+1)*(n+2))) ∧
      ∀ f : I → ℕ, Fits T (apart I) (fun i => p^(f i)) →
        Q*(m*(2*Fintype.card I*(n+1)+1-m)) ≤ 2*(∑ i, f i) := by
  classical
  obtain ⟨N,c,h,hc,ha,sz,expensive⟩ := cap_witness hm hr
  obtain ⟨Q,pos,bd⟩ := large_payroll c p m hk
  obtain ⟨z,hz⟩ := avoid_large_index
    (fun j : Family I × (I → Obs p m (Fin N × Fin Q)) =>
        exceptional (blow Q c) j.2 j.1)
  refine ⟨Q,N,fixed (blow Q c) z,fun i => Q*(∑ v, h i v),pos,
    fixed_multi _ _,scalar_upper c hp z together_valid
      ⟨h,(add_iff _ _).mp ha,fun _ => le_rfl⟩,?_,?_⟩
  · rw [←mul_sum,←sz,cost];ring
  have budget : Budget c Q (fixed (blow Q c) z) := by
    apply budget_lower c hp hc
    intro F K ok
    have u := hz (F,K) (in_exceptional _ _ _ z ok)
    rw [Nat.card_prod] at u
    exact u.trans ((Nat.mul_le_mul_left _ (count_all _ _ _ _)).trans
      (Nat.le_mul_of_pos_right _ (by decide)))
  intro f ok
  rw [mul_sum]
  apply budget_exact c budget apart_valid (fun _ => 2) (fun _ => le_rfl) _ bd f ok
  intro a ca
  rw [mass,←mul_sum]
  exact expensive _ ((power_iff _ _).mpr ca)

end
end PricedCover
