import GuardedDuality.Orbit

/-! # An unconditional counterexample to exact dual-cost invariance

No scheme, access oracle, price certificate or inequality is an input to
the final theorem. The guard and padding layers are built over a uniform
seven-bit secret. The same finite structure separates the dual from the
closed entropic bound and the original from normal-quotient schemes.
-/
namespace GuardedDuality.Witness
open Channel

lemma log_count (L : List ℕ) :
    (0:ℝ) < ((L.map F).prod : ℕ) ∧
    Real.logb 128 ((L.map F).prod : ℕ) = (L.map (fun i => Real.logb 128 (F i))).sum := by
  induction L with
  | nil => simp
  | cons i L ih =>
    simp only [List.map_cons,List.prod_cons,Nat.cast_mul,List.sum_cons]
    exact ⟨mul_pos (positive i) ih.1,by rw [Real.logb_mul (positive i).ne' ih.1.ne',ih.2]⟩

lemma entropy (S) : Real.logb 128 (stabilizer S).index = h 128 S := by
  have p : (0 : ℝ) < (stabilizer S).index := by
    rw [Subgroup.index_eq_card]
    exact_mod_cast (Nat.card_pos : 0 < Nat.card (Sym ⧸ stabilizer S))
  have t : ((stabilizer S).index : ℝ) * ((fibers S).map F).prod = F 12 := by
    exact_mod_cast balance S
  obtain ⟨u,v⟩ := log_count (fibers S)
  rw [h,test,← t,Real.logb_mul p.ne' u.ne',v,add_sub_cancel_right]

lemma profile_eq : process.H = target 128 := by
  funext S
  rw [Source.H,copies,Nat.cast_pow,Real.logb_pow,entropy]
  norm_num [target]

set_option maxRecDepth 12000 in
lemma small_index : (stabilizer Finset.univ).index < 2 ^ 1046 := by
  have t : F 12 < 2 ^ 1046 * ((fibers Finset.univ).map F).prod := by decide +kernel
  rw [← balance Finset.univ] at t
  exact Nat.lt_of_mul_lt_mul_right t

lemma cap : process.H Finset.univ ≤ 2999800 := by
  have p : (0 : ℝ) < (stabilizer Finset.univ).index := by
    rw [Subgroup.index_eq_card]
    exact_mod_cast (Nat.card_pos : 0 < Nat.card (Sym ⧸ stabilizer Finset.univ))
  have t : ((stabilizer Finset.univ).index : ℝ) ≤ 2 ^ 1046 := by exact_mod_cast small_index.le
  have e : Real.logb 128 2 = (1:ℝ) / 7 := by
    have v := Real.logb_pow 128 2 7
    rw [show (2:ℝ)^7 = 128 by norm_num, Real.logb_self_eq_one (by norm_num)] at v
    norm_num at v
    linarith only [v]
  have y := Real.logb_le_logb_of_le (b := 128) (by norm_num) p t
  rw [Real.logb_pow,e] at y
  rw [Source.H,copies,Nat.cast_pow,Real.logb_pow]
  norm_num at y ⊢
  linarith only [y]

end GuardedDuality.Witness

namespace GuardedDuality

/-- There is a connected, exactly perfect seven-bit scheme with cost at
most 3,000,000. Its Shannon bound and its dual's Shannon bound are both
3,000,000, but the dual's almost-entropic bound and the original's
homomorphic bound each exceed that number by a positive margin. -/
theorem counterexample : Channel.Achievable 128 3000000 :=
  Witness.process.reduction Witness.cap Witness.profile_eq

end GuardedDuality
