import ProductFlags.Rigidity
import Mathlib.Topology.Order.Compact

/-! Quantitative stability of the reciprocal-cost plateau bound. -/

noncomputable section
open Finset Real Set

namespace ProductFlags.StabilityGap

def base : ℝ := 1/log 2

def rate (t : ℝ) : ℝ := max 2 t*(1-1/t)/log t

private theorem log_bounds : (1:ℝ)/2 < log 2 ∧ log 2 < 1 := by
  have h := log_lt_sub_one_of_pos (show 0 < (1:ℝ)/2 by norm_num) (by norm_num)
  rw [log_div (by norm_num) (by norm_num),log_one,zero_sub] at h
  exact ⟨by linarith,by linarith [log_lt_sub_one_of_pos (show (0:ℝ) < 2 by norm_num) (by norm_num)]⟩

private theorem base_bounds : 1 < base ∧ base < 2 := by
  have h := log_bounds
  have lp : 0 < log 2 := by linarith
  unfold base
  constructor
  · exact (lt_div_iff₀ lp).mpr (by linarith)
  · exact (div_lt_iff₀ lp).mpr (by linarith)

private theorem rate_min {t : ℝ} (ht : 1 < t) : base ≤ rate t ∧ (base=rate t ↔ t=2) := by
  have p : 0 < log t := log_pos ht
  have q := Rigidity.sharp_run_scalar ht (le_max_left 2 t) (le_max_right 2 t)
  have e : log t/log 2=base*log t := by unfold base; ring
  rw [e] at q
  refine ⟨(le_div_iff₀ p).mpr q.1,?_⟩
  rw [rate,eq_div_iff p.ne',q.2]
  constructor
  · exact And.left
  · intro r
    exact ⟨r, by simp [r]⟩

private theorem rate_cont : ContinuousOn rate (Ioi 1) := by
  have hlog : ContinuousOn log (Ioi 1) := continuousOn_log.mono (fun t ht => by
    have hn : 0 < t := lt_trans zero_lt_one ht
    exact hn.ne')
  unfold rate
  apply ((continuous_const.max continuous_id).continuousOn.mul
    (continuous_const.continuousOn.sub (continuous_const.continuousOn.div continuous_id.continuousOn ?_))).div hlog
  · intro t ht
    exact (log_pos ht).ne'
  · intro t ht
    exact (show 0 < t from lt_trans zero_lt_one ht).ne'
private theorem near_one {t : ℝ} (ht : 1 < t) : 2/t ≤ rate t := by
  have lp := log_pos ht
  have tp : 0 < t := by linarith
  have lo := (log_lt_sub_one_of_pos tp (ne_of_gt ht)).le
  unfold rate
  apply (le_div_iff₀ lp).mpr
  have x := mul_le_mul_of_nonneg_left lo (show 0 ≤ (2:ℝ)/t by positivity)
  have p : 0 ≤ 1-1/t := by
    have x := (div_le_iff₀ tp).mpr (by simpa using ht.le : (1:ℝ) ≤ 1*t)
    linarith
  have y := mul_le_mul_of_nonneg_right (le_max_left (2:ℝ) t) p
  have e : (2/t)*(t-1)=2*(1-1/t) := by field_simp
  rw [e] at x
  exact x.trans y

private theorem at_large {t : ℝ} (ht : 2 ≤ t) : √t/4 ≤ rate t := by
  have sp : 0 < √t := sqrt_pos.2 (by linarith)
  have st : 1 < √t := by simpa using sqrt_lt_sqrt (by norm_num : (0:ℝ) ≤ 1) (by linarith : (1:ℝ) < t)
  have lp : 0 < log t := log_pos (by linarith)
  have hh := log_lt_sub_one_of_pos sp (ne_of_gt st)
  rw [log_sqrt (by linarith : 0 ≤ t)] at hh
  have ub : log t ≤ 2*√t := by linarith
  have e : (√t/4)*(2*√t)=t/2 := by nlinarith [Real.sq_sqrt (by linarith : 0 ≤ t)]
  have xt : (√t/4)*log t ≤ t/2 := (mul_le_mul_of_nonneg_left ub (by positivity)).trans_eq e
  unfold rate
  apply (le_div_iff₀ lp).mpr
  rw [max_eq_right ht]
  have te : t*(1-1/t)=t-1 := by field_simp
  rw [te]
  linarith

/-- Strict minimum at the doubling ratio, upgraded to a uniform
positive gap away from that ratio. The two noncompact ends are
controlled explicitly rather than included in the compact search. -/
theorem uniform_gap (ε : ℝ) (ep : 0 < ε) :
    ∃ δ : ℝ,0 < δ ∧ ∀ t : ℝ,1 < t → ε ≤ |t-2| → base+δ ≤ rate t := by
  have bb := base_bounds
  let L := (1+2/base)/2
  let U := (4*(base+1))^2
  have p : 0 < base := by linarith [bb.1]
  have q : 1 < 2/base := (lt_div_iff₀ p).mpr (by linarith [bb.2])
  have L1 : 1 < L := by dsimp [L]; linarith
  have Lcap : L < 2/base := by dsimp [L]; linarith
  have U2 : 2 ≤ U := by
    dsimp [U]
    nlinarith only [bb.1,sq_nonneg (base-1)]
  have near (t : ℝ) (ht : 1 < t) (hL : t ≤ L) : 2/L ≤ rate t :=
    (div_le_div_of_nonneg_left (by norm_num) (by linarith) hL).trans (near_one ht)
  have large (t : ℝ) (hU : U ≤ t) : base+1 ≤ rate t := by
    have h := sqrt_le_sqrt hU
    rw [show √U=4*(base+1) by
      dsimp [U]; rw [sqrt_sq_eq_abs,abs_of_pos (by positivity)]] at h
    exact (show base+1 ≤ √t/4 by linarith).trans (at_large (U2.trans hU))
  have δ0 : 0 < 2/L-base := by
    have a := (lt_div_iff₀ p).mp Lcap
    have b := (lt_div_iff₀ (by linarith : 0 < L)).mpr (by simpa [mul_comm] using a)
    linarith
  let K := Icc L U ∩ {t : ℝ | ε ≤ |t-2|}
  have compact : IsCompact K := isCompact_Icc.inter_right
    (isClosed_le continuous_const (continuous_abs.comp (continuous_id.sub continuous_const)))
  have sub : K⊆Ioi 1 := fun _ h => L1.trans_le h.1.1
  have mid : ∃ δ : ℝ,0 < δ ∧ ∀ t∈K,base+δ ≤ rate t := by
    by_cases e : K.Nonempty
    · obtain ⟨z,hz,low⟩ := compact.exists_isMinOn e (rate_cont.mono sub)
      have zr := rate_min (sub hz)
      have zn : z≠2 := by
        intro eq
        have hn := hz.2
        simp [eq,ep.not_ge] at hn
      have sp : 0 < rate z-base := sub_pos.mpr (lt_of_le_of_ne zr.1 (fun h => zn (zr.2.mp h)))
      exact ⟨rate z-base,sp,fun t ht => by linarith [isMinOn_iff.mp low t ht]⟩
    · exact ⟨1,by norm_num,fun t ht => (e ⟨t,ht⟩).elim⟩
  obtain ⟨δ,dp,md⟩ := mid
  refine ⟨min (2/L-base) (min 1 δ),lt_min δ0 (lt_min zero_lt_one dp),fun t h b => ?_⟩
  rcases le_or_gt t L with hL|hL
  · linarith [near t h hL,min_le_left (2/L-base) (min 1 δ)]
  rcases le_or_gt U t with hU|hU
  · have x : min (2/L-base) (min 1 δ) ≤ 1 := (min_le_right _ _).trans (min_le_left _ _)
    linarith [large t hU]
  have x : min (2/L-base) (min 1 δ) ≤ δ := (min_le_right _ _).trans (min_le_right _ _)
  have ht : t∈K := ⟨⟨hL.le,hU.le⟩,b⟩
  linarith [md t ht]


/-- The stability threshold measures both the ratio and the
actual plateau height, not just the minimum permitted height. -/
def bad (ε t D : ℝ) : Prop := ε ≤ |t-2| ∨ 1+ε ≤ D/2

noncomputable instance (ε t D : ℝ) : Decidable (bad ε t D) := Classical.propDecidable _

theorem plateau_stable (ε : ℝ) (ep : 0 < ε) :
    ∃ δ : ℝ,0 < δ ∧ ∀ t D : ℝ, 1 < t → 2 ≤ D → t ≤ D →
      base*log t+(if bad ε t D then δ*log t else 0) ≤ D*(1-1/t) := by
  obtain ⟨c,cp,uniform⟩ := uniform_gap ε ep
  let r : ℝ := (2+2*ε)/(2+ε)
  have den : 0 < (2:ℝ)+ε := by positivity
  have r1 : 1 < r := (lt_div_iff₀ den).mpr (by linarith)
  have rp : 0 < r := by linarith
  have pp : 0 < base := by linarith [base_bounds.1]
  let δ := min c (r*base-base)
  have pδ : 0 < δ := lt_min cp (by nlinarith [mul_pos (sub_pos.mpr r1) pp])
  refine ⟨δ,pδ,fun t D ht d2 dt => ?_⟩
  have p : 0 < log t := log_pos ht
  have tp : 0 < t := by linarith
  have v0 : 0 ≤ 1-1/t := by
    have h := (div_le_iff₀ tp).mpr (by simpa using ht.le : (1:ℝ) ≤ 1*t)
    linarith
  have m := max_le d2 dt
  have base0 := (le_div_iff₀ p).mp (rate_min ht).1
  change base*log t ≤ max 2 t*(1-1/t) at base0
  by_cases hbad : bad ε t D
  · rw [if_pos hbad,←add_mul]
    rcases hbad with htbad|hDbad
    · have h1 := (le_div_iff₀ p).mp (uniform t ht htbad)
      change (base+c)*log t ≤ max 2 t*(1-1/t) at h1
      exact (mul_le_mul_of_nonneg_right (show base+δ ≤ base+c by linarith [show δ ≤ c from min_le_left c (r*base-base)]) p.le).trans
        (h1.trans (mul_le_mul_of_nonneg_right m v0))
    · by_cases htbad : ε ≤ |t-2|
      · have h1 := (le_div_iff₀ p).mp (uniform t ht htbad)
        change (base+c)*log t ≤ max 2 t*(1-1/t) at h1
        exact (mul_le_mul_of_nonneg_right (show base+δ ≤ base+c by linarith [show δ ≤ c from min_le_left c (r*base-base)]) p.le).trans
          (h1.trans (mul_le_mul_of_nonneg_right m v0))
      · have tm : max 2 t ≤ 2+ε := max_le (by linarith)
          (by linarith [(abs_lt.mp (lt_of_not_ge htbad)).2])
        have rd : r*max 2 t ≤ D := by
          have a := mul_le_mul_of_nonneg_left tm rp.le
          have re : r*(2+ε)=2+2*ε := (div_mul_cancel₀ _ den.ne')
          rw [re] at a
          exact a.trans (by linarith)
        have u := mul_le_mul_of_nonneg_left base0 rp.le
        have v := mul_le_mul_of_nonneg_right rd v0
        have hδ : δ ≤ r*base-base := min_le_right _ _
        have scal := mul_le_mul_of_nonneg_right hδ p.le
        nlinarith only [scal,u,v]
  · rw [if_neg hbad,add_zero]
    exact base0.trans (mul_le_mul_of_nonneg_right m v0)


structure Run where
  left : ℕ
  right : ℕ
  height : ℕ

def Run.Valid (d : ℕ→ℕ) (r : Run) : Prop :=
  1 ≤ r.left ∧ r.left < r.right ∧ 2*r.left ≤ r.height ∧ r.right ≤ r.height ∧
  (∀ j∈Finset.Ico r.left r.right,d j=r.height) ∧ (r.left=1 ∨ d (r.left-1)≠r.height)

def Chain (d : ℕ→ℕ) (N : ℕ) : List Run→Prop
  | [] => N=1
  | r::rs => r.right=N ∧ r.Valid d ∧ Chain d r.left rs

def Run.ratio (r : Run) : ℝ := (r.right:ℝ)/r.left

def Run.normalizedHeight (r : Run) : ℝ := (r.height:ℝ)/r.left

def Run.weight (r : Run) : ℝ := log r.ratio

def Run.cost (r : Run) : ℝ := r.normalizedHeight*(1-1/r.ratio)

def cost (rs : List Run) : ℝ := (rs.map Run.cost).sum

def length (rs : List Run) : ℝ := (rs.map Run.weight).sum

def badLength (ε : ℝ) (rs : List Run) : ℝ :=
  (rs.map (fun r => if bad ε r.ratio r.normalizedHeight then r.weight else 0)).sum

/-- The schedule decomposes into the genuine maximal plateaus,
truncated only at the cutoff. -/
theorem exists_chain {d : ℕ→ℕ} (sched : Schedule d) {N : ℕ} (hn : 1 ≤ N) :
    ∃ rs, Chain d N rs := by
  induction N using Nat.strong_induction_on with
  | h N ih =>
    by_cases eq : N=1
    · exact ⟨[],eq⟩
    · have ng : 1 < N := lt_of_le_of_ne hn fun e => eq e.symm
      obtain ⟨a,D,ha,an,ah,nh,dv,edge⟩ := Rigidity.last_maximal_plateau sched ng
      obtain ⟨rs,h⟩ := ih a an ha
      exact ⟨⟨a,N,D⟩::rs,rfl,⟨ha,an,ah,nh,dv,edge⟩,h⟩

theorem chain_totals {d : ℕ→ℕ} {N : ℕ} {rs : List Run} (h : Chain d N rs) :
    length rs=log (N:ℝ) ∧ cost rs=integrated d N := by
  induction rs generalizing N with
  | nil =>
    change N=1 at h
    subst N
    simp [length,cost,integrated]
  | cons r rs ih =>
    obtain ⟨rn,⟨ap,ab,_,_,eq,_⟩,rc⟩ := h
    obtain ⟨u,v⟩ := ih rc
    have a0 : (0:ℝ) < r.left := by exact_mod_cast (show 0 < r.left by omega)
    have b0 : (0:ℝ) < r.right := by exact_mod_cast (show 0 < r.right by omega)
    have w : r.cost=(r.height:ℝ)*(1/(r.left:ℝ)-1/(r.right:ℝ)) := by
      unfold Run.cost Run.ratio Run.normalizedHeight
      field_simp
    subst N
    constructor
    · simp only [length,List.map_cons,List.sum_cons,Run.weight,Run.ratio]
      change log ((r.right:ℝ)/r.left)+length rs=log (r.right:ℝ)
      rw [u,log_div b0.ne' a0.ne']
      ring
    · change r.cost+cost rs=integrated d r.right
      rw [w,v,Rigidity.integrated_plateau ap ab.le eq]
      ring

theorem chain_bound {d : ℕ→ℕ} {ε δ : ℝ}
    (p : ∀ t D : ℝ,1 < t → 2 ≤ D → t ≤ D →
      base*log t+(if bad ε t D then δ*log t else 0) ≤ D*(1-1/t))
    {N : ℕ} {rs : List Run} (h : Chain d N rs) :
    base*length rs+δ*badLength ε rs ≤ cost rs := by
  induction rs generalizing N with
  | nil => simp [length,badLength,cost]
  | cons r rs ih =>
    obtain ⟨_,⟨ap,ab,aD,bD,_,_⟩,rc⟩ := h
    have a0 : (0:ℝ) < r.left := by exact_mod_cast (show 0 < r.left by omega)
    have ha : (r.left:ℝ) < r.right := by exact_mod_cast ab
    have hd2 : (2:ℝ)*r.left ≤ r.height := by exact_mod_cast aD
    have dt : (r.right:ℝ) ≤ r.height := by exact_mod_cast bD
    have wt : 1 < r.ratio := (lt_div_iff₀ a0).mpr (by simpa using ha)
    have wd : 2 ≤ r.normalizedHeight := (le_div_iff₀ a0).mpr hd2
    have wb : r.ratio ≤ r.normalizedHeight := div_le_div_of_nonneg_right dt a0.le
    have h₀ := p r.ratio r.normalizedHeight wt wd wb
    have h₁ := ih rc
    change base*r.weight+(if bad ε r.ratio r.normalizedHeight then δ*r.weight else 0) ≤ r.cost at h₀
    have f : (if bad ε r.ratio r.normalizedHeight then δ*r.weight else 0) =
        δ*(if bad ε r.ratio r.normalizedHeight then r.weight else 0) := by
      by_cases b : bad ε r.ratio r.normalizedHeight <;> simp [b]
    rw [f] at h₀
    change base*(r.weight+length rs)+δ*((if bad ε r.ratio r.normalizedHeight then r.weight else 0)+
      badLength ε rs) ≤ r.cost+cost rs
    linarith only [h₀,h₁]

/-- The quantitative schedule statement: any positive fraction
of bad logarithmic length forces a fixed positive excess in
normalized mean. It specializes directly along any sequence of cutoffs. -/
theorem stability_budget (ε : ℝ) (ep : 0 < ε) :
    ∃ δ : ℝ,0 < δ ∧ ∀ (d : ℕ→ℕ) (N : ℕ), Schedule d → 1 < N →
      ∃ rs, Chain d N rs ∧
        δ*(badLength ε rs/log (N:ℝ)) ≤ integrated d N/log (N:ℝ)-base := by
  obtain ⟨δ,dp,p⟩ := plateau_stable ε ep
  refine ⟨δ,dp,fun d N sched hn => ?_⟩
  obtain ⟨rs,ce⟩ := exists_chain sched hn.le
  obtain ⟨le,co⟩ := chain_totals ce
  have ne : 0 < log (N:ℝ) := log_pos (by exact_mod_cast hn)
  have bound := chain_bound p ce
  rw [le,co] at bound
  refine ⟨rs,ce,?_⟩
  rw [←mul_div_assoc,le_sub_iff_add_le]
  -- Rewrite base as base log(N) / log(N) and compare numerators.
  calc
    _ = (δ*badLength ε rs+base*log (N:ℝ))/log (N:ℝ) := by field_simp
    _ ≤ _ := div_le_div_of_nonneg_right (by linarith) ne.le



open Filter
open scoped Topology

/-- Along near-optimal cutoffs the proportion of logarithmic
length in plateaus violating either tolerance tends to zero. -/
theorem near_optimal {d : ℕ→ℕ} (sched : Schedule d) (N : ℕ→ℕ)
    (large : ∀ᶠ n in atTop,1 < N n)
    (mean : Tendsto (fun n => integrated d (N n)/log (N n:ℝ)) atTop (𝓝 base))
    (ε η : ℝ) (ep : 0 < ε) (hp : 0 < η) :
    ∀ᶠ n in atTop,∃ rs, Chain d (N n) rs ∧ badLength ε rs/log (N n:ℝ) ≤ η := by
  obtain ⟨δ,dp,H⟩ := stability_budget ε ep
  have h := (tendsto_order.mp mean).2 (base+δ*η) (by linarith [mul_pos dp hp])
  filter_upwards [large,h] with n hn hm
  obtain ⟨rs,ce,b⟩ := H d (N n) sched hn
  refine ⟨rs,ce,?_⟩
  have e := b.trans_lt (show integrated d (N n)/log (N n:ℝ)-base < δ*η by
    change integrated d (N n)/log (N n:ℝ) < base+δ*η at hm
    linarith)
  exact (lt_of_mul_lt_mul_left e dp.le).le


end ProductFlags.StabilityGap
