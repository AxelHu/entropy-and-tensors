import PricedCover.SharpCap
import PricedCover.Scalar

/-! At fixed arity, prime and exponent, the cost separation
approaches the sharp finite-exponent constant. -/
namespace PricedCover
open Finset Function LocalDecoder
noncomputable section
variable {m : ℕ} {I V : Type}

variable {p r n L : ℕ} [Fintype I] [DecidableEq I] [Nonempty I] [NeZero p]

theorem scalar_gap (hp : p.Prime) (hk : 3 ≤ Fintype.card I)
    (hm : m = Fintype.card I * n + r + 1) (hr : r ≤ Fintype.card I) (hL : 0 < L) :
    ∃ (s N : ℕ) (T : Data p m I (Fin N × Fin (L*s)) → Cyc p m) (b : I → ℕ),
      0 < s ∧ DataMulti T ∧ Fits T (together I) (fun i => p^(b i)) ∧
      2 * (∑ i, b i) = L*s*(Fintype.card I * ((n+1)*(n+2))) ∧
      ∀ f : I → ℕ, Fits T (apart I) (fun i => p^(f i)) →
        (L*s+1-s)*(m*(2*Fintype.card I*(n+1)+1-m)) ≤ 2*(∑ i, f i) := by
  obtain ⟨N,c,h,hc,ha,sz,expensive⟩ := cap_witness hm hr
  let s := Nat.card (Family I) + Fintype.card I * p * (m * Fintype.card (Fin N) * L)^2 + 1
  have hs : 0 < s := Nat.succ_pos _
  have bd := threshold c hp hk L (show
    Nat.card (Family I) + Fintype.card I*p*(m*Fintype.card (Fin N)*L)^2 < s from Nat.lt_succ_self _)
  obtain ⟨T,multi,pay⟩ := scalar_realization c hp hc (Nat.le_mul_of_pos_left s hL) bd
  refine ⟨s,N,T,fun i => L*s*(∑ v, h i v),hs,multi,?_,?_,?_⟩
  · exact (pay _ together_valid _).1 ⟨h,(add_iff _ _).mp ha,fun _ => le_rfl⟩
  · rw [←mul_sum,←sz,cost];ring
  intro f ok
  obtain ⟨a,ca,le⟩ := (pay _ apart_valid _).2 ok
  have lo := expensive _ ((power_iff _ _).mpr ca)
  apply le_trans (Nat.mul_le_mul_left (L*s+1-s) lo)
  rw [mul_left_comm,cost,mul_sum]
  exact Nat.mul_le_mul_left _ (sum_le_sum fun i _ =>
    (Nat.pow_le_pow_iff_right hp.one_lt).mp (le i))

end
end PricedCover
