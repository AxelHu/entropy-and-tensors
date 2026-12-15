import PricedCover.Payroll
import PricedCover.Joint

/-! A summed deficit bound gives constant additive loss in arity
three, and exact weighted integer optima at sufficiently large scale
in higher arity. -/
namespace PricedCover
open Finset Function LocalDecoder
noncomputable section
variable {p m : ℕ} {I V : Type}

variable [Fintype I] [DecidableEq I] [Fintype V] [NeZero p]
  {Q M u : ℕ} (c : (I → V) → ℕ)

def toll (Q p m : ℕ) (_c : (I → V) → ℕ) :=
  Nat.card (Family I) * 2 + Fintype.card I * p * (m * Fintype.card (V × Fin Q))^2

omit [DecidableEq I] [NeZero p] in
lemma envelope_toll (hp : p.Prime) :
    envelope Q c p m * 2 ≤ p^(toll Q p m c) := by
  unfold envelope toll
  rw [mul_right_comm,pow_add]
  exact Nat.mul_le_mul_right _ (Nat.lt_two_pow_self.le.trans
    (Nat.pow_le_pow_left hp.two_le _))

def Budget (c : (I → V) → ℕ) (Q : ℕ) (T : Data p m I (V × Fin Q) → Cyc p m) :=
  ∀ F : Family I, Valid F → ∀ w : I → ℕ, ∀ M, (∀ i, w i ≤ M) →
    ∀ u, (∀ a, Covers F c a → u ≤ mass w a) →
    ∀ b : I → ℕ, Fits T F (fun i => p^(b i)) →
    Q^(Fintype.card I) * (Q*u) ≤ Q^(Fintype.card I) * (∑ i, w i * b i) + Q*M*toll Q p m c

theorem budget_lower (hp : p.Prime) (hc : ∀ e, c e ≤ m)
    {z : Tags p m I (V × Fin Q)} (hz : ∀ F K, Realizes K F (fixed (blow Q c) z) →
      size (exceptional (blow Q c) K F) ≤ envelope Q c p m * 2) :
    Budget c Q (fixed (blow Q c) z) := by
  rintro F hf w D hw d hu b ⟨K,hK,hb⟩
  obtain ⟨a,v,ok,lo,hi⟩ := pay_lower hp (m:=m) (c:=blow Q c) (fun e => hc (fun i => (e i).1))
    (exceptional_test (blow Q c) K F)
  have hit : ∑ e, v e ≤ toll Q p m c :=
    (Nat.pow_le_pow_iff_right hp.one_lt).mp ((hi.trans (hz F K hK)).trans (envelope_toll c hp))
  have cheap : mass w a ≤ ∑ i, w i * b i :=
    sum_le_sum fun i _ => Nat.mul_le_mul_left _ ((Nat.pow_le_pow_iff_right hp.one_lt).mp
      ((lo i).trans (hb i)))
  exact (payroll hf hw hu ok).trans
    (Nat.add_le_add (Nat.mul_le_mul_left _ cheap) (Nat.mul_le_mul_left _ hit))

omit [NeZero p] in
theorem budget_exact {T : Data p m I (V × Fin Q) → Cyc p m} (h : Budget c Q T)
    {F : Family I} (hf : Valid F) (w : I → ℕ) (hw : ∀ i, w i ≤ M)
    (hu : ∀ a, Covers F c a → u ≤ mass w a)
    (hQ : Q*M*toll Q p m c < Q^(Fintype.card I))
    (b : I → ℕ) (hb : Fits T F (fun i => p^(b i))) :
    Q*u ≤ ∑ i, w i * b i := by
  have l := h F hf w M hw u hu b hb
  by_contra! bad
  have key := Nat.mul_le_mul_left (Q^(Fintype.card I)) bad
  rw [Nat.mul_succ] at key
  omega

variable [DecidableEq V] {r : ℕ}

theorem joint_realization (i j : I) (d : i ≠ j)
    (hp : p.Prime) (hc : ∀ e, c e ≤ m)
    (hr : ∀ a, AddCover c a → r ≤ cost a) (eqr : ∃ a, AddCover c a ∧ cost a = r)
    (Q : ℕ) :
    ∃ T : Data p m I (V × Fin Q) → Cyc p m, DataMulti T ∧ Budget c Q T ∧
      Fintype.card (Data p m I (V × Fin Q)) ≤ (quiet i T).card * p^(Q*r) ∧
      (quiet i T).card * p^(Q*r) ≤
        2 * (Fintype.card (Labels m I V) * Fintype.card (Data p m I (V × Fin Q))) ∧
    ∀ s, s ≤ Q → envelope Q c p m * 2 < p^(s^Fintype.card I) →
    ∀ F : Family I, Valid F → ∀ b : I → ℕ,
      (Feasible c F p Q b → Fits T F b) ∧ (Fits T F b → Feasible c F p (Q+1-s) b) := by
  obtain ⟨z,up,hz⟩ := bias_typical c i hp hc hr Q
  obtain ⟨a,ha,he⟩ := eqr
  have h₀ := bias_lower c i j d hp ha z
  rw [he] at h₀
  refine ⟨fixed (blow Q c) z,fixed_multi _ _,budget_lower c hp hc hz,h₀,up,
    fun s hs hQ F hf b => ⟨scalar_upper c hp z hf,force_cover c hp hc hs hz hQ F b⟩⟩

end
end PricedCover
