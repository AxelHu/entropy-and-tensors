import WordSpectrum.Pool
import WordSpectrum.Ceiling

/-! The cyclic groups of any one prime-power tower force the full extra ordinal power. -/
noncomputable section
namespace WordSpectrum
open BiasSpectrum Set Filter Topology
open scoped BigOperators Classical Ordinal

variable {d m p : ℕ} {c : Symbol (d+2)}

lemma prime_length_pow (hp : p.Prime) (n : ℕ) : primeLength (p^n) = n := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ',length_step hp (pow_pos hp.pos _),ih]

lemma powers_zero {C : Set ℝ} (hp : p.Prime)
    (h : ∀ n : ℕ, (p:ℝ)⁻¹^n ∈ stage (closure C) (ω^(d:Rank)*n)) :
    (0:ℝ) ∈ stage (closure C) (ω^((d+1:ℕ):Rank)) := by
  have hp' : 1 < (p:ℝ) := by exact_mod_cast hp.one_lt
  have hp₀ := inv_pos.mpr (zero_lt_one.trans hp')
  have ht := tendsto_pow_atTop_nhds_zero_of_lt_one hp₀.le (inv_lt_one_of_one_lt₀ hp')
  rw [Nat.cast_succ,←Order.succ_eq_add_one]
  apply mem_stage.mpr
  refine ⟨isClosed_closure.mem_of_tendsto ht (Eventually.of_forall fun n => stage_subset _ _ (h n)),?_⟩
  intro b hb
  obtain ⟨n,hn⟩ := Ordinal.lt_omega0_opow_succ.mp hb
  apply accPt_iff_nhds.mpr
  intro V hv
  obtain ⟨l,hv',hl⟩ := ((ht.eventually hv).and (eventually_ge_atTop n)).exists
  have hle : ω^(d:Rank) * (n:Rank) ≤ ω^(d:Rank) * (l:Rank) :=
    mul_le_mul_right (show (n:Rank) ≤ l by exact_mod_cast hl) _
  exact ⟨_,⟨hv',stage_anti (hn.le.trans hle) (h l)⟩,(pow_pos hp₀ l).ne'⟩

theorem pool_rank (hc : Primitive c) (hm : 0 < m) :
    exactRank (d+1) (pool c m) := by
  apply ceiling (pool_sub c hm)
  apply powers_zero Nat.prime_two
  intro n
  have h := final_moment (A:=ZMod (2^n)) hc hm
  rw [Nat.card_eq_fintype_card,ZMod.card,prime_length_pow Nat.prime_two,
    Nat.cast_pow,← inv_pow] at h
  apply stage_mono (closure_mono (fixed_sub (A:=ZMod (2^n)) c m)) _
  rw [h]
  exact mem_singleton _

end WordSpectrum
