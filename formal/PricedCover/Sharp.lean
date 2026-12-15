import PricedCover.Arrivals

/-! Finite scalar examples: exact additive and power costs, and
a dual certificate for every intermediate support family. -/
namespace PricedCover
open Finset Function LocalDecoder
noncomputable section
variable {p m : ℕ} {I V : Type}

variable [Fintype I] [DecidableEq I] [NeZero p]
  {N : ℕ} {n w : I → ℕ} {F : Family I}

theorem stair_obstruction (hp : p.Prime) (hF : Valid F)
    (hn : ∀ i, n i ≤ N) (hw : ∀ i, 0 < w i) (room : ∑ i, n i * w i ≤ m)
    {M : ℕ} (maximal : ∀ s ∈ F, ∑ i ∈ s, w i ≤ M)
    (big : stairTarget n w ≤ 2*M*N)
    (K : I → Obs p m (Fin N)) (L : Obs p m (I → Fin N))
    (h : Decodes K L F (tensor (demand (stairs N n w)))) :
    p^(stairTarget n w) ≤ volume K L ^ (2*M) := by
  have hc : ∀ e, demand (stairs N n w) e ≤ m :=
    fun e => (demand_bound _ _).trans ((stair_exponent hn).le.trans room)
  obtain ⟨a,h,le⟩ := (exact_team hp hc hF (volume K L)).mp ⟨K,L,h,le_rfl⟩
  apply le_trans _ (Nat.pow_le_pow_left le (2*M))
  rw [←pow_mul,mul_comm (cost a)]
  exact Nat.pow_le_pow_right hp.pos (steps_lower hn hw maximal big h)

variable [Nonempty I]

theorem stair_box (hp : p.Prime) (hn : ∀ i, n i ≤ N)
    (room : ∑ i, n i * w i ≤ m) (big : cost (height (stairs N n w)) ≤ N) (B : ℕ) :
    (∃ K : I → Obs p m (Fin N), ∃ L : Obs p m (I → Fin N),
      Box K L (tensor (demand (stairs N n w))) ∧ volume K L ≤ B) ↔
    p^(cost (height (stairs N n w))) ≤ B := by
  have hc : ∀ e, demand (stairs N n w) e ≤ m :=
    fun e => (demand_bound _ _).trans ((stair_exponent hn).le.trans room)
  rw [box_exact hp hc]
  constructor
  · rintro ⟨a,h,e⟩
    exact (Nat.pow_le_pow_right hp.pos (add_min _ (by simpa using big) h)).trans e
  · exact fun h => ⟨height _,fun _ => le_rfl,h⟩

def unitStep (I : Type) : I → ℕ := fun _ => 1

omit [DecidableEq I] [Nonempty I] in
lemma sum_target (n : I → ℕ) : stairTarget n (unitStep I) =
    (∑ i, n i) * ((∑ i, n i)+1) := by
  simp [stairTarget,unitStep,sq,mul_add]

theorem stair_split (hp : p.Prime) (hn : ∀ i, n i ≤ N)
    (room : ∑ i, n i ≤ m) (big : (∑ i, n i) * ((∑ i, n i)+1) ≤ 2*N) (B : ℕ) :
    (∃ K : I → Obs p m (Fin N), ∃ L : Obs p m (I → Fin N),
      Split K L (tensor (demand (stairs N n (unitStep I)))) ∧ volume K L ≤ B) ↔
    p^((∑ i, n i)*((∑ i, n i)+1)) ≤ B^2 := by
  let d := stairs N n (unitStep I)
  have hc : ∀ e, demand d e ≤ m :=
    fun e => (demand_bound _ _).trans ((stair_exponent hn).le.trans
      (by simpa [unitStep] using room))
  rw [split_exact hp hc]
  constructor
  · rintro ⟨a,h,e⟩
    apply le_trans _ (Nat.pow_le_pow_left e 2)
    rw [←pow_mul,mul_comm (cost a),←sum_target]
    have s := steps_lower (M:=1) (w:=unitStep I) hn (fun _ => Nat.zero_lt_one)
      (F:=apart I) (by simp [apart,unitStep])
      (by simpa [sum_target] using big) ((power_iff _ _).mp h)
    exact Nat.pow_le_pow_right hp.pos (by simpa using s)
  · intro h
    refine ⟨allDone d,arrival_cover d,?_⟩
    have e : 2 * cost (allDone d) = (∑ i, n i) * ((∑ i, n i)+1) := by
      rw [←sum_target,←stair_target hn]
      simpa only [unitStep,one_mul,cost] using
        arrivals_cost d (unitStep I) (respects (w:=unitStep I))
    rw [←e,mul_comm 2,pow_mul] at h
    by_contra! q
    exact (not_lt.mpr h) (Nat.pow_lt_pow_left q (by decide))

end
end PricedCover
