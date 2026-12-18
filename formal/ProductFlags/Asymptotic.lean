import ProductFlags.Results
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Topology.Algebra.Order.Field
import Mathlib.Tactic

/-! Limiting logarithmic bounds for the exact finite laws, with both
upper and lower envelopes verified and simultaneous dyadic attainment. -/

noncomputable section
open Filter Real Finset
open scoped Topology

namespace ProductFlags.Asymptotic

private theorem log_nat_to_top : Tendsto (fun n : ℕ => log (n:ℝ)) atTop atTop :=
  Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop

private theorem log_quotient_zero (f : ℕ→ℝ) (B : ℝ)
    (h : ∀ᶠ n in atTop, |f n|≤B) :
    Tendsto (fun n => f n/log (n:ℝ)) atTop (𝓝 0) := by
  have ref : Tendsto (fun n : ℕ => B / log (n:ℝ)) atTop (𝓝 0) := by
    have H := (tendsto_inv_atTop_zero.comp log_nat_to_top).const_mul B
    simpa only [div_eq_mul_inv,mul_zero] using H
  apply Metric.tendsto_nhds.mpr
  intro ε ep
  filter_upwards [h,ref.eventually_lt_const ep,eventually_ge_atTop (2:ℕ)] with n hb ht hn
  have pos : 0<log (n:ℝ) := Real.log_pos (by exact_mod_cast (show 1<n by omega))
  rw [Real.dist_eq,sub_zero,abs_div,abs_of_pos pos]
  exact (div_le_div_of_nonneg_right hb pos.le).trans_lt ht

private theorem base_log_bounds {n : ℕ} (hn : 0<n) :
    (Nat.log 2 n:ℝ)*log 2 ≤ log n ∧ log n ≤ (Nat.log 2 n:ℝ)*log 2+log 2 := by
  have L : (2:ℝ)^Nat.log 2 n≤n := by exact_mod_cast Nat.pow_log_le_self 2 hn.ne'
  have U : (n:ℝ)≤(2:ℝ)^(Nat.log 2 n+1) := by exact_mod_cast (block_band n hn).1.le
  have L' := log_le_log (by positivity) L
  have U' := log_le_log (show (0:ℝ)<n by exact_mod_cast hn) U
  rw [log_pow] at L' U'
  push_cast at U'
  exact ⟨L',by linarith⟩

theorem logTwo_normalized :
    Tendsto (fun n : ℕ => (Nat.log 2 n:ℝ)/log (n:ℝ)) atTop (𝓝 (1/log 2)) := by
  have h2 : 0<log 2 := Real.log_pos (by norm_num)
  have bounded : ∀ᶠ n : ℕ in atTop, |(Nat.log 2 n:ℝ)-log (n:ℝ)/log 2|≤1 := by
    filter_upwards [eventually_ge_atTop (1:ℕ)] with n hn
    obtain ⟨hl,hr⟩ := base_log_bounds (show 0<n from hn)
    have a := (le_div_iff₀ h2).mpr hl
    have b := (div_le_iff₀ h2).mpr (show log (n:ℝ)≤((Nat.log 2 n:ℝ)+1)*log 2 by linarith)
    exact abs_le.mpr ⟨by linarith,by linarith⟩
  have B := log_quotient_zero _ 1 bounded
  have H := B.const_add (1/log 2)
  rw [add_zero] at H
  apply H.congr'
  filter_upwards [eventually_ge_atTop (2:ℕ)] with n hn
  have pos : 0<log (n:ℝ) := Real.log_pos (by exact_mod_cast (show 1<n by omega))
  field_simp [pos.ne',h2.ne']; ring

theorem minimal_normalized :
    Tendsto (fun n : ℕ => minimal n/log (n:ℝ)) atTop (𝓝 (1/log 2)) := by
  let u (n : ℕ) := 2-(2:ℝ)^(Nat.log 2 n+1)/n
  have bd : ∀ᶠ n : ℕ in atTop, |u n|≤1 := by
    filter_upwards [eventually_ge_atTop (1:ℕ)] with n hn
    have p : (0:ℝ)<n := by exact_mod_cast hn
    obtain ⟨l,h⟩ := block_band n (show 0<n from hn)
    have l' : (n:ℝ)<(2:ℝ)^(Nat.log 2 n+1) := by exact_mod_cast l
    have h' : (2:ℝ)^(Nat.log 2 n+1)≤2*n := by exact_mod_cast h
    have L := (le_div_iff₀ p).mpr (show (1:ℝ)*n≤(2:ℝ)^(Nat.log 2 n+1) by simpa using l'.le)
    have U := (div_le_iff₀ p).mpr h'
    exact abs_le.mpr ⟨by dsimp [u]; linarith,by dsimp [u]; linarith⟩
  have H := logTwo_normalized.add (log_quotient_zero u 1 bd)
  rw [add_zero] at H
  exact H.congr (fun n => by rw [←add_div]; congr 1; unfold minimal u; ring)

theorem optimum_frequency_normalized {r : ℝ} (hr : 1≤r) :
    Tendsto (fun n : ℕ => optimum (test r) (log r) n/log (n:ℝ)) atTop
      (𝓝 (log r/log 2)) := by
  have rp : 0<r := by linarith
  have hlog : 0≤log r := log_nonneg hr
  have bd : ∀ᶠ n : ℕ in atTop, |test r (block n) n|≤log r := by
    filter_upwards [eventually_ge_atTop (1:ℕ)] with n hn
    have px : 0<(n:ℝ) := by exact_mod_cast hn
    have h' := (block_band n (show 0<n from hn)).1
    have le := log_le_log px (show (n:ℝ)≤block n by exact_mod_cast h'.le)
    unfold test
    exact abs_le.mpr ⟨le_trans (neg_nonpos.mpr hlog) (le_max_left _ _),
      max_le hlog (by linarith)⟩
  have H := (logTwo_normalized.mul_const (log r)).add (log_quotient_zero _ _ bd)
  have e : 1/log 2*log r+0=log r/log 2 := by ring
  rw [e] at H
  exact H.congr (fun n => by unfold optimum; rw [add_div]; ring)

theorem envelopes {d : ℕ→ℕ} (hd : Schedule d) {r : ℝ} (hr : 1≤r) (hr2 : r≤2)
    {ε : ℝ} (ep : 0<ε) :
    ∀ᶠ n : ℕ in atTop,
      1/log 2-ε < integrated d n/log (n:ℝ) ∧
      total (test r) d n/log (n:ℝ) < log r/log 2+ε := by
  have hL := minimal_normalized.eventually_const_lt
    (show 1/log 2-ε<1/log 2 by linarith)
  have hU := (optimum_frequency_normalized hr).eventually_lt_const
    (show log r/log 2<log r/log 2+ε by linarith)
  filter_upwards [hL,hU,eventually_ge_atTop (2:ℕ)] with n hl hu hn
  have pos : 0<log (n:ℝ) := log_pos (by exact_mod_cast (show 1<n by omega))
  obtain ⟨m,c⟩ := hd.optimal (show 1≤n by omega)
  exact ⟨hl.trans_le (div_le_div_of_nonneg_right m pos.le),
    (div_le_div_of_nonneg_right (c r hr hr2) pos.le).trans_lt hu⟩

theorem dyadic_limits {r : ℝ} (hr : 1≤r) (hr2 : r≤2) :
    Tendsto (fun n : ℕ => integrated block n/log (n:ℝ)) atTop (𝓝 (1/log 2)) ∧
    Tendsto (fun n : ℕ => total (test r) block n/log (n:ℝ)) atTop (𝓝 (log r/log 2)) := by
  constructor
  · apply minimal_normalized.congr'
    filter_upwards [eventually_ge_atTop (1:ℕ)] with n hn
    rw [optimum_mean hn]
  · apply (optimum_frequency_normalized hr).congr'
    filter_upwards [eventually_ge_atTop (1:ℕ)] with n hn
    rw [optimum_law hr hr2 hn]


/-- The actual discrete harmonic mean of the offset flag costs:
d at j corresponds to size j+1. The missing size-one term has zero
normalized limit. -/
def discreteMean (d : ℕ→ℕ) (N : ℕ) : ℝ :=
  ∑ j ∈ Ico 1 N, (d j:ℝ)/((j:ℝ)+1)^2

private theorem integrated_le_discrete (d : ℕ→ℕ) {M N : ℕ} (mp : 1≤M) (mn : M≤N) :
    integrated d N ≤ integrated d M + (1+1/(M:ℝ))*discreteMean d N := by
  unfold integrated discreteMean
  rw [←sum_Ico_consecutive _ mp mn]
  apply add_le_add_right
  rw [mul_sum]
  calc
    _ ≤ ∑ j ∈ Ico M N,(1+1/(M:ℝ))*((d j:ℝ)/((j:ℝ)+1)^2) := by
      apply sum_le_sum
      intro j hj
      have Mj := (mem_Ico.mp hj).1
      have Jp : 0<(j:ℝ) := by exact_mod_cast (show 0<j from mp.trans Mj)
      have Mp : 0<(M:ℝ) := by exact_mod_cast mp
      have e : (d j:ℝ)/(j*((j:ℝ)+1)) =
          (1+1/(j:ℝ))*((d j:ℝ)/((j:ℝ)+1)^2) := by
        field_simp
      rw [e]
      exact mul_le_mul_of_nonneg_right
        (add_le_add_right (one_div_le_one_div_of_le Mp (by exact_mod_cast Mj)) 1)
        (by positivity)
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg
      (fun j hj => mem_Ico.mpr ⟨mp.trans (mem_Ico.mp hj).1,(mem_Ico.mp hj).2⟩)
      (fun _ _ _ => by positivity)

/-- The asymptotic mean bound also holds for the discrete weight 1/n²,
without assuming any linear upper bound on the schedule. -/
theorem discrete_mean_eventual {d : ℕ→ℕ} (hd : Schedule d) {ε : ℝ} (ep : 0<ε) :
    ∀ᶠ n : ℕ in atTop, 1/log 2-ε < discreteMean d n/log (n:ℝ) := by
  let c : ℝ := 1/log 2
  have cp : 0<c := one_div_pos.mpr (log_pos (by norm_num))
  obtain ⟨M,hM⟩ := exists_nat_gt (max 1 (4*c/ε))
  have mp : 1≤M := by exact_mod_cast (le_max_left (1:ℝ) (4*c/ε)).trans hM.le
  have mpos : 0<(M:ℝ) := by exact_mod_cast mp
  have hsmall : c/(M:ℝ)<ε/4 := by
    have u := (div_lt_iff₀ ep).mp ((le_max_right (1:ℝ) _).trans_lt hM)
    apply (div_lt_iff₀ mpos).mpr
    nlinarith
  have lim := log_quotient_zero (fun _ => integrated d M) |integrated d M|
    (Eventually.of_forall fun _ => le_rfl)
  have lo := (envelopes hd (r:=1) (by norm_num) (by norm_num)
    (ε:=ε/2) (by positivity : 0<ε/2)).mono fun n h => h.1
  filter_upwards [lo,lim.eventually_lt_const (show 0<ε/4 by positivity),
    eventually_ge_atTop M,eventually_ge_atTop (2:ℕ)] with n L hC Mle hn
  have ln : 0<log (n:ℝ) := log_pos (by exact_mod_cast (show 1<n by omega))
  by_contra! bad
  have q := div_le_div_of_nonneg_right (integrated_le_discrete d mp Mle) ln.le
  rw [add_div,mul_div_assoc] at q
  have bb := mul_le_mul_of_nonneg_left bad (show 0<=(1+1/(M:ℝ)) by positivity)
  have e : (1+1/(M:ℝ))*(c-ε)≤c-ε+c/(M:ℝ) := by
    rw [add_mul,one_mul,mul_sub,one_div_mul_eq_div]
    linarith [mul_nonneg (show 0≤1/(M:ℝ) by positivity) ep.le]
  change c-ε/2 < integrated d n/log (n:ℝ) at L
  linarith [q.trans (add_le_add_right (bb.trans e) _)]


/-- Original harmonic frequency, using d j at prefix size j+1. -/
def discreteFrequency (d : ℕ→ℕ) (r : ℝ) (N : ℕ) : ℝ :=
  ∑ j ∈ Ico 1 N, if (d j:ℝ)≤r*((j:ℝ)+1) then 1/((j:ℝ)+1) else 0

private theorem one_div_le_log_gap {j : ℕ} (jp : 0<j) :
    1/((j:ℝ)+1)≤log ((j:ℝ)+1)-log (j:ℝ) := by
  have p : (0:ℝ)<j := by exact_mod_cast jp
  have q : (0:ℝ)<(j:ℝ)+1 := by positivity
  have H := log_le_sub_one_of_pos (div_pos p q)
  rw [log_div p.ne' q.ne'] at H
  have e : 1/((j:ℝ)+1)=1-(j:ℝ)/((j:ℝ)+1) := by field_simp; ring
  linarith

private theorem log_gap_le_one_div {j : ℕ} (jp : 0<j) :
    log ((j:ℝ)+1)-log (j:ℝ)≤1/(j:ℝ) := by
  have p : (0:ℝ)<j := by exact_mod_cast jp
  have q : (0:ℝ)<(j:ℝ)+1 := by positivity
  have H := log_le_sub_one_of_pos (div_pos q p)
  rw [log_div q.ne' p.ne',add_div,div_self p.ne'] at H
  linarith

private theorem test_step_bounds (r : ℝ) (D j : ℕ) (jp : 0<j) :
    0≤test r D (j+1)-test r D j ∧
      test r D (j+1)-test r D j≤log ((j:ℝ)+1)-log (j:ℝ) := by
  have h := log_le_log (by exact_mod_cast jp : (0:ℝ)<j)
    (show (j:ℝ)≤j+1 by linarith)
  unfold test
  push_cast
  constructor
  · apply sub_nonneg.mpr
    exact max_le_max le_rfl (by linarith)
  · simp only [max_def]
    split_ifs <;> linarith

private theorem shifted_frequency_bound {d : ℕ→ℕ} {r r' : ℝ} (r'p : 0<r')
    {M N : ℕ} (mp : 1≤M) (mn : M≤N) (shift : r≤(r'-r)*M)
    (gt : r≤r') (dp : ∀ j, 0<d j) :
    discreteFrequency d r N≤discreteFrequency d r M+total (test r') d N := by
  unfold discreteFrequency total
  rw [←sum_Ico_consecutive _ mp mn]
  apply add_le_add_right
  calc
    _ ≤ ∑ j ∈ Ico M N, (test r' (d j) (j+1)-test r' (d j) j) := by
      apply sum_le_sum
      intro j hj
      have jm := (mem_Ico.mp hj).1
      have jp : 0<j := mp.trans jm
      by_cases ok : (d j:ℝ)≤r*((j:ℝ)+1)
      · rw [if_pos ok]
        have hmul : (r'-r)*M≤(r'-r)*j :=
          mul_le_mul_of_nonneg_left (by exact_mod_cast jm) (by linarith)
        have dsmall : (d j:ℝ)≤r'*j := by nlinarith
        have lp := log_le_log (by exact_mod_cast dp j : (0:ℝ)<d j) dsmall
        have j0 : (0:ℝ)<j := by exact_mod_cast jp
        rw [log_mul r'p.ne' j0.ne'] at lp
        have lJ := log_le_log j0 (show (j:ℝ)≤j+1 by linarith)
        unfold test
        push_cast
        rw [max_eq_right (by linarith),max_eq_right (by linarith)]
        linarith [one_div_le_log_gap jp]
      · rw [if_neg ok]
        exact (test_step_bounds _ _ _ jp).1
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg
      (fun j hj => mem_Ico.mpr ⟨mp.trans (mem_Ico.mp hj).1,(mem_Ico.mp hj).2⟩)
      (fun j hj _ => (test_step_bounds _ _ _ (mem_Ico.mp hj).1).1)

private theorem unweighted_frequency_ceiling (d : ℕ→ℕ) (r : ℝ) {n : ℕ} (hn : 1≤n) :
    discreteFrequency d r n≤log (n:ℝ) := by
  unfold discreteFrequency
  calc
    _ ≤ ∑ j ∈ Ico 1 n, (log ((j:ℝ)+1)-log (j:ℝ)) := by
      apply sum_le_sum
      intro j hj
      have h := one_div_le_log_gap (mem_Ico.mp hj).1
      split_ifs
      · exact h
      · exact (by positivity : 0≤1/((j:ℝ)+1)).trans h
    _ = _ := by
      simp only [← Nat.cast_succ]
      rw [sum_Ico_sub (fun j : ℕ => log (j:ℝ)) hn]
      norm_num

theorem discrete_frequency_eventual {d : ℕ→ℕ} (hd : Schedule d) {r : ℝ}
    (hr : 1≤r) (hr2 : r≤2) {ε : ℝ} (ep : 0<ε) :
    ∀ᶠ n : ℕ in atTop, discreteFrequency d r n/log (n:ℝ) < log r/log 2+ε := by
  have l2 : 0<log 2 := log_pos (by norm_num)
  rcases hr2.eq_or_lt with e|lt
  · subst r
    filter_upwards [eventually_ge_atTop (2:ℕ)] with n hn
    have lp : 0<log (n:ℝ) := log_pos (by exact_mod_cast (show 1<n by omega))
    rw [div_self l2.ne']
    have q := div_le_div_of_nonneg_right (unweighted_frequency_ceiling d 2 (show 1≤n by omega)) lp.le
    rw [div_self lp.ne'] at q
    linarith
  let r' := min 2 (r * exp (ε*log 2/4))
  have rp : 0<r := by linarith
  have ex : 1<exp (ε*log 2/4) := (Real.one_lt_exp_iff).mpr (by positivity)
  have rlt : r<r' := lt_min lt (by nlinarith [mul_pos rp (show 0<exp (ε*log 2/4)-1 by linarith)])
  have r'p : 0<r' := rp.trans rlt
  have r1 : 1≤r' := hr.trans rlt.le
  have r2 : r'≤2 := min_le_left _ _
  have R : log r'/log 2≤log r/log 2+ε/4 := by
    have tmp := log_le_log r'p (show r'≤r*exp (ε*log 2/4) from min_le_right _ _)
    rw [log_mul rp.ne' (exp_pos _).ne',log_exp] at tmp
    apply (div_le_iff₀ l2).mpr
    rw [add_mul,div_mul_cancel₀ _ l2.ne']
    linarith
  obtain ⟨M,hM⟩ := exists_nat_gt (max 1 (r/(r'-r)))
  have mp : 1≤M := by exact_mod_cast ((le_max_left (1:ℝ) (r/(r'-r))).trans hM.le)
  have shift : r≤(r'-r)*M := by
    have h := (div_lt_iff₀ (sub_pos.mpr rlt)).mp ((le_max_right (1:ℝ) _).trans_lt hM)
    exact (h.trans_eq (mul_comm _ _)).le
  have lim := log_quotient_zero (fun _ => discreteFrequency d r M) |discreteFrequency d r M|
    (Eventually.of_forall fun _ => le_rfl)
  have hi := (envelopes hd r1 r2 (ε:=ε/4) (by positivity : 0<ε/4)).mono fun _ h => h.2
  filter_upwards [hi,lim.eventually_lt_const (show 0<ε/4 by positivity),
    eventually_ge_atTop M,eventually_ge_atTop (2:ℕ)] with n hI hC hM hn
  have ln : 0<log (n:ℝ) := log_pos (by exact_mod_cast (show 1<n by omega))
  have q := div_le_div_of_nonneg_right
    (shifted_frequency_bound r'p mp hM shift rlt.le (fun j => (Nat.succ_pos j).trans_le (hd.space j))) ln.le
  rw [add_div] at q
  linarith


private theorem block_schedule : Schedule block := by
  constructor
  · intro n
    by_cases h : n=0
    · subst n; decide
    · exact (block_band n (Nat.pos_of_ne_zero h)).1
  · intro n h
    have k : 2^Nat.log 2 (n+1)≤n+1 := Nat.pow_log_le_self 2 (Nat.succ_ne_zero n)
    have p : 2^Nat.log 2 (n+1)=n+1 := by
      by_contra neq
      have le : 2^Nat.log 2 (n+1)≤n :=
        (Nat.lt_succ_iff).mp (lt_of_le_of_ne k neq)
      have cap : n < 2^(Nat.log 2 (n+1)+1) :=
        (Nat.lt_succ_self n).trans (Nat.lt_pow_succ_log_self (by decide : 1<2) (n+1))
      have e := Nat.log_eq_of_pow_le_of_lt_pow le cap
      exact h (by unfold block; rw [e])
    unfold block
    rw [pow_succ,p,Nat.mul_comm]

private theorem reciprocal_gap_sum {N : ℕ} (hN : 1≤N) :
    (∑ j ∈ Ico 1 N, (1/(j:ℝ)-1/((j:ℝ)+1))) = 1-1/(N:ℝ) := by
  have q := sum_Ico_sub (fun j : ℕ => -(1/(j:ℝ))) hN
  have eq (j : ℕ) : -(1/((j:ℝ)+1))- -(1/(j:ℝ))=1/(j:ℝ)-1/((j:ℝ)+1) := by ring
  simp only [Nat.cast_succ,eq] at q
  norm_num at q
  rw [sum_sub_distrib]
  simp only [one_div]
  exact q.trans (by ring)

private theorem freq_discrete_lower {d : ℕ→ℕ} {r : ℝ} (rp : 0<r) {N : ℕ} (hn : 1≤N) :
    total (test r) d N ≤ discreteFrequency d r N + 1 := by
  unfold total discreteFrequency
  calc
    _ ≤ ∑ j ∈ Ico 1 N, ((if (d j:ℝ)≤r*((j:ℝ)+1) then 1/((j:ℝ)+1) else 0) +
        (1/(j:ℝ)-1/((j:ℝ)+1))) := by
      apply sum_le_sum
      intro j hj
      have jp : 0<j := (mem_Ico.mp hj).1
      have p : (0:ℝ)<j := by exact_mod_cast jp
      by_cases c : (d j:ℝ)≤r*((j:ℝ)+1)
      · rw [if_pos c]
        linarith [(test_step_bounds r (d j) j jp).2,log_gap_le_one_div jp]
      · rw [if_neg c]
        have big : r*((j:ℝ)+1)≤d j := le_of_not_ge c
        have le := log_le_log (mul_pos rp (by positivity : (0:ℝ)<(j:ℝ)+1)) big
        have lj := log_le_log p (show (j:ℝ)≤j+1 by linarith)
        rw [log_mul rp.ne' (by positivity : ((j:ℝ)+1)≠0)] at le
        unfold test
        push_cast
        rw [max_eq_left (by linarith),max_eq_left (by linarith),sub_self,zero_add]
        exact sub_nonneg.mpr (one_div_le_one_div_of_le p (by linarith))
    _ ≤ _ := by
      rw [sum_add_distrib,reciprocal_gap_sum hn]
      linarith [show (0:ℝ)≤1/(N:ℝ) by positivity]

private theorem discrete_mean_compare {d : ℕ→ℕ} (h : ∀ j, 1≤j → d j≤2*j)
    {N : ℕ} (hn : 1≤N) :
    integrated d N-2≤discreteMean d N ∧ discreteMean d N ≤ integrated d N := by
  have dif : integrated d N-discreteMean d N≤2 := by
    unfold integrated discreteMean
    rw [←sum_sub_distrib]
    calc
      _ ≤ ∑ j ∈ Ico 1 N, 2*(1/(j:ℝ)-1/((j:ℝ)+1)) := by
        apply sum_le_sum
        intro j hj
        have p : (0:ℝ)<j := by exact_mod_cast (mem_Ico.mp hj).1
        have e : (d j:ℝ)/(j*((j:ℝ)+1))-(d j:ℝ)/((j:ℝ)+1)^2 =
            (d j:ℝ)/(j*((j:ℝ)+1)^2) := by field_simp; ring
        have dcap : (d j:ℝ)≤2*j := by exact_mod_cast h j (mem_Ico.mp hj).1
        rw [e]
        have le := div_le_div_of_nonneg_right dcap
          (show (0:ℝ)≤j*((j:ℝ)+1)^2 by positivity)
        apply le.trans
        have e' : 2*(1/(j:ℝ)-1/((j:ℝ)+1)) = 2/(j*((j:ℝ)+1)) := by field_simp; ring
        rw [e']
        have cancel : 2*(j:ℝ)/(j*((j:ℝ)+1)^2)=2/((j:ℝ)+1)^2 := by field_simp
        rw [cancel,div_le_div_iff₀ (by positivity) (by positivity)]
        nlinarith
      _ ≤ _ := by
        rw [←mul_sum,reciprocal_gap_sum hn]
        linarith [show (0:ℝ)≤1/(N:ℝ) by positivity]
  refine ⟨by linarith,?_⟩
  unfold integrated discreteMean
  apply sum_le_sum
  intro j hj
  have p : (0:ℝ)<j := by exact_mod_cast (mem_Ico.mp hj).1
  apply div_le_div_of_nonneg_left (by positivity) (by positivity)
  nlinarith

/-- Attainment as actual limits for the discrete harmonic mean and
harmonic frequency at every r between one and two. -/
theorem discrete_dyadic_limits {r : ℝ} (hr : 1≤r) (hr2 : r≤2) :
    Tendsto (fun n : ℕ => discreteMean block n/log (n:ℝ)) atTop (𝓝 (1/log 2)) ∧
    Tendsto (fun n : ℕ => discreteFrequency block r n/log (n:ℝ)) atTop (𝓝 (log r/log 2)) := by
  obtain ⟨hm,hf⟩ := dyadic_limits hr hr2
  constructor
  · refine tendsto_order.2 ⟨?_,?_⟩
    · intro b hb
      have e : 0<1/log 2-b := sub_pos.mpr hb
      have q := discrete_mean_eventual block_schedule e
      simpa only [sub_sub_cancel] using q
    · intro b hb
      filter_upwards [hm.eventually_lt_const hb,eventually_ge_atTop (2:ℕ)] with n hn np
      have ln : 0<log (n:ℝ) := log_pos (by exact_mod_cast (show 1<n by omega))
      have z := (discrete_mean_compare (fun j hj => (block_band j hj).2) (show 1≤n by omega)).2
      exact (div_le_div_of_nonneg_right z ln.le).trans_lt hn
  · refine tendsto_order.2 ⟨?_,?_⟩
    · intro b hb
      have ep : 0<(log r/log 2-b)/2 := by linarith
      have h := hf.eventually_const_lt
        (show b+(log r/log 2-b)/2<log r/log 2 by linarith)
      have z := log_quotient_zero (fun _ => (1:ℝ)) 1 (Eventually.of_forall fun _ => by norm_num)
      filter_upwards [h,z.eventually_lt_const ep,eventually_ge_atTop (2:ℕ)] with n hn hz np
      have ln : 0<log (n:ℝ) := log_pos (by exact_mod_cast (show 1<n by omega))
      have u := div_le_div_of_nonneg_right
        (freq_discrete_lower (d:=block) (show 0<r by linarith) (show 1≤n by omega)) ln.le
      rw [add_div] at u
      linarith
    · intro b hb
      have p : 0<b-log r/log 2 := sub_pos.mpr hb
      have h := discrete_frequency_eventual block_schedule hr hr2 p
      exact h.mono fun _ hn => by linarith

end ProductFlags.Asymptotic
