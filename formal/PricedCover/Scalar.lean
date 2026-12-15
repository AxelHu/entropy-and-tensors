import PricedCover.Replicas

/-! A single untagged scalar tensor simultaneously realizes the
coverage profiles of *all* team families to vanishing relative error. -/
namespace PricedCover
open Finset Function LocalDecoder
noncomputable section
variable {p m : ℕ} {I V : Type}

variable [Fintype I] [DecidableEq I] [Fintype V] [NeZero p]

def envelope (Q : ℕ) (_c : (I → V) → ℕ) (hp m : ℕ) :=
  Nat.card (Family I) * hp^(Fintype.card I * hp * (m * Fintype.card (V × Fin Q))^2)

lemma scalar_from_cover (hp : p.Prime) {c : (I → V) → ℕ} {F : Family I}
    (hf : Valid F) {a : I → V → ℕ} (h : Covers F c a) (z : Tags p m I V) :
    Realizes (fun i => coord p m (a i)) F (fixed c z) := by
  have hs := pay_upper (m:=m) hp hf a (fun _ => 0) (c:=c) (fun e => h e)
  rw [zero_coord] at hs
  obtain ⟨J,f,A,ha,hv,eq⟩ := hs
  refine ⟨J,f,fun j x => A j x z,fun j x i u v => (ha j).input x i u v z,
    fun j => ?_,fun x => eq x z⟩
  obtain ⟨s,hs,v⟩ := hv j
  exact ⟨s,hs,fun x hx => v x hx z Submodule.mem_top⟩

def Fits (T : Data p m I V → Cyc p m) (F : Family I) (b : I → ℕ) : Prop :=
  ∃ K : I → Obs p m V, Realizes K F T ∧ ∀ i, size (K i) ≤ b i

def Feasible (c : (I → V) → ℕ) (F : Family I) (p n : ℕ) (b : I → ℕ) : Prop :=
  ∃ a, Covers F c a ∧ ∀ i, p^(n * ∑ v, a i v) ≤ b i

variable {Q s : ℕ} (c : (I → V) → ℕ)

lemma scalar_upper (hp : p.Prime) (z : Tags p m I (V × Fin Q))
    {F : Family I} (hf : Valid F) {b : I → ℕ} (h : Feasible c F p Q b) :
    Fits (fixed (blow Q c) z) F b := by
  obtain ⟨a,ha,hb⟩ := h
  let extended := fun i (u : V × Fin Q) => a i u.1
  have cv : Covers F (blow Q c) extended := fun e => ha (fun i => (e i).1)
  refine ⟨_,scalar_from_cover hp hf cv z,fun i => (coord_cost hp _).trans ?_⟩
  rw [Fintype.sum_prod_type]
  simp only [extended,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_id,←mul_sum]
  exact hb i

theorem scalar_realization (hp : p.Prime) (hc : ∀ e, c e ≤ m)
    (hs : s ≤ Q)
    (hQ : envelope Q c p m < p^(s^Fintype.card I)) :
    ∃ T : Data p m I (V × Fin Q) → Cyc p m, DataMulti T ∧
    ∀ F : Family I, Valid F → ∀ b : I → ℕ,
      (Feasible c F p Q b → Fits T F b) ∧ (Fits T F b → Feasible c F p (Q+1-s) b) := by
  obtain ⟨z,hz⟩ := generic_obstruction (blow Q c) hp (m:=m)
    (fun e => hc (fun i => (e i).1))
  refine ⟨fixed (blow Q c) z,fun x i u v => (tensor_multi _).input x i u v z,
    fun F hf b => ⟨scalar_upper c hp z hf,?_⟩⟩
  rintro ⟨K,hK,hb⟩
  obtain ⟨a,u,ok,lo,hi⟩ := hz F K hK
  have lt : ∑ e, u e < s^Fintype.card I :=
    (Nat.pow_lt_pow_iff_right hp.one_lt).mp (hi.trans_lt hQ)
  exact ⟨_,replica_cover c F hs ok lt,fun i =>
    (Nat.pow_le_pow_right hp.pos (quantile_cost s a i)).trans ((lo i).trans (hb i))⟩

omit [DecidableEq I] [NeZero p] in
theorem threshold (hp : p.Prime) (hk : 3 ≤ Fintype.card I)
    (L : ℕ) (big : Nat.card (Family I) + Fintype.card I * p *
        (m * Fintype.card V * L)^2 < s) :
    envelope (L*s) c p m < p^(s^Fintype.card I) := by
  let d := Nat.card (Family I)
  let R := Fintype.card I * p * (m * Fintype.card V * L)^2
  have pos : 0 < s := lt_of_le_of_lt (Nat.zero_le _) big
  have e : Fintype.card I * p * (m * Fintype.card (V × Fin (L*s)))^2 = R*s^2 := by
    rw [Fintype.card_prod,Fintype.card_fin]
    unfold R;ring
  unfold envelope
  rw [e]
  have h₁ : d ≤ p^d := Nat.lt_two_pow_self.le.trans (Nat.pow_le_pow_left hp.two_le _)
  apply lt_of_le_of_lt (Nat.mul_le_mul_right _ h₁)
  rw [←pow_add,Nat.pow_lt_pow_iff_right hp.one_lt]
  calc
    _ ≤ d*s^2+R*s^2 := Nat.add_le_add (Nat.le_mul_of_pos_right _ (by positivity)) le_rfl
    _ = (d+R)*s^2 := by rw [add_mul]
    _ < s*s^2 := Nat.mul_lt_mul_of_pos_right big (by positivity)
    _ = s^3 := by ring
    _ ≤ _ := Nat.pow_le_pow_right pos hk

end
end PricedCover
