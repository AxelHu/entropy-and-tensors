import PricedCover.BoxBias
import PricedCover.Markov

/-! One coefficient choice realizes every cost profile asymptotically,
while the normalized phase bias is within a constant of the box bound. -/
namespace PricedCover
open Finset Function LocalDecoder
noncomputable section
variable {p m : ℕ} {I V : Type}


open scoped Classical

variable [Fintype I] [DecidableEq I] [Fintype V] [DecidableEq V] [NeZero p]
  {Q s r : ℕ} (c : (I → V) → ℕ)

lemma bias_lower (i j : I) (d : i ≠ j) (hp : p.Prime)
    {a : I → V → ℕ} (ha : AddCover c a)
    (z : Tags p m I (V × Fin Q)) :
    Fintype.card (Data p m I (V × Fin Q)) ≤
      (quiet i (fixed (blow Q c) z)).card * p^(Q * cost a) := by
  let b := fun i (u : V × Fin Q) => a i u.1
  let K := fun i => coord p m (b i)
  have cv : AddCover (blow Q c) b := fun e => ha (fun i => (e i).1)
  have z₀ : ∀ x ∈ block K, fixed (blow Q c) z x = 0 :=
    fun x hx => from_add hp cv x (mem_filter.mp hx).2 z Submodule.mem_top
  rw [←block_card K]
  refine Nat.mul_le_mul (quiet_box _ (fixed_multi _ _) i j d K z₀)
    ((prod_le_prod' (fun i _ => coord_cost (m:=m) hp (b i))).trans ?_)
  simp only [prod_pow_eq_pow_sum,b,Fintype.sum_prod_type,sum_const,
    card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_id,←mul_sum,cost,le_refl]

lemma bias_typical (i : I) (hp : p.Prime) (hc : ∀ e, c e ≤ m)
    (hr : ∀ a, AddCover c a → r ≤ cost a) (Q : ℕ) :
    ∃ z : Tags p m I (V × Fin Q),
      (quiet i (fixed (blow Q c) z)).card * p^(Q*r) ≤
        2 * (Fintype.card (Labels m I V) * Fintype.card (Data p m I (V × Fin Q))) ∧
    ∀ F K, Realizes K F (fixed (blow Q c) z) →
      size (exceptional (blow Q c) K F) ≤ envelope Q c p m * 2 := by
  let f := fun z : Tags p m I (V × Fin Q) => (quiet i (fixed (blow Q c) z)).card * p^(Q*r)
  let D := Fintype.card (Labels m I V) * Fintype.card (Data p m I (V × Fin Q))
  have h : ∑ z, f z ≤ Fintype.card (Tags p m I (V × Fin Q)) * D := by
    unfold f
    rw [←sum_mul,average_character,mul_comm (silence _ _ _).card,mul_assoc]
    exact Nat.mul_le_mul_left _ (silence_bound hp c hc r hr Q)
  obtain ⟨z,hz,ok⟩ := avoid_mass (fun j : Family I × (I → Obs p m (V × Fin Q)) =>
    exceptional (blow Q c) j.2 j.1) _ (small_cost _ _ h)
  refine ⟨z,(mem_filter.mp hz).2,fun F K hK => ?_⟩
  have q := ok (F,K) (in_exceptional _ K F z hK)
  rw [Nat.card_prod] at q
  exact q.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (count_all _ _ p m)))

omit [DecidableEq V] in
lemma force_cover (hp : p.Prime) (hc : ∀ e, c e ≤ m) (hs : s ≤ Q)
    {z : Tags p m I (V × Fin Q)} (hz : ∀ F K, Realizes K F (fixed (blow Q c) z) →
      size (exceptional (blow Q c) K F) ≤ envelope Q c p m * 2)
    (hQ : envelope Q c p m * 2 < p^(s^Fintype.card I)) (F : Family I) (b : I → ℕ) :
    Fits (fixed (blow Q c) z) F b → Feasible c F p (Q+1-s) b := by
  rintro ⟨K,hK,hb⟩
  obtain ⟨w,u,ok,lo,hi⟩ := pay_lower hp (m:=m) (c:=blow Q c) (fun e => hc (fun i => (e i).1))
    (exceptional_test (blow Q c) K F)
  have lt : ∑ e, u e < s^Fintype.card I :=
    (Nat.pow_lt_pow_iff_right hp.one_lt).mp ((hi.trans (hz F K hK)).trans_lt hQ)
  exact ⟨_,replica_cover c F hs ok lt,fun k =>
    (Nat.pow_le_pow_right hp.pos (quantile_cost s w k)).trans ((lo k).trans (hb k))⟩


end
end PricedCover
