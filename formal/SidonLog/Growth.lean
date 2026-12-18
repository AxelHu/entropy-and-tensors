import SidonLog.LevelTests
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic

/-! Converting prescribed separated layer sizes into counting
growth, with both logarithmic exponents in the manuscript. -/

noncomputable section
open Finset Real

namespace SidonLog.Growth

def upto (layers : ℕ→Finset ℕ) (n x : ℕ) : Finset ℕ :=
  ((range (n+1)).biUnion layers).filter (·≤x)

theorem layer_reduction (layers : ℕ→Finset ℕ) (lo : ℕ→ℕ) (mono : Monotone lo)
    (inside : ∀ k z,z∈layers k → lo k≤z) {n x : ℕ} (nhi : x<lo (n+1)) (y : ℕ) :
    y∈upto layers n x ↔ y≤x ∧ ∃ j,y∈layers j := by
  simp only [upto,mem_filter,mem_biUnion,mem_range]
  constructor
  · rintro ⟨⟨j,_,e⟩,le⟩
    exact ⟨le,j,e⟩
  · rintro ⟨xy,j,e⟩
    refine ⟨⟨j,?_,e⟩,xy⟩
    by_contra! h
    exact (nhi.trans_le ((mono h).trans (inside j y e))).not_ge xy

private theorem geometric_sum (R : ℕ→ℝ) (R0 : ∀ n,0≤R n) {q : ℝ}
    (hq : 1<q) (grow : ∀ n,q*R n≤R (n+1)) (n : ℕ) :
    ∑ i∈range (n+1),R i≤q/(q-1)*R n := by
  let a := q/(q-1)
  have apos : 0<a := div_pos (by linarith) (by linarith)
  have ge : 1≤a := (le_div_iff₀ (by linarith : 0<q-1)).mpr (by linarith)
  have e : (a-1)*q=a := by
    dsimp [a]
    field_simp [show q-1≠0 by linarith]
    ring
  have b0 : 0≤a-1 := by linarith
  change _≤a*R n
  induction n with
  | zero =>
    simp
    nlinarith [mul_nonneg b0 (R0 0)]
  | succ n hn =>
    rw [sum_range_succ]
    have x := mul_le_mul_of_nonneg_left (grow n) b0
    rw [←mul_assoc,e] at x
    linarith

/-- Uniform two-sided count in each full gap between the starts
of consecutive layers, measured in the current prescribed size. -/
theorem count_sandwich (layers : ℕ→Finset ℕ) (lo hi : ℕ→ℕ)
    (inside : ∀ k z,z∈layers k → lo k≤z ∧ z≤hi k)
    (gap : ∀ k,hi k<lo (k+1)) (box : ∀ k,lo k≤hi k)
    (R : ℕ→ℝ) (R0 : ∀ n,0≤R n) {q Q c C : ℝ}
    (hq : 1<q) (hQ : 0<Q) (hc : 0≤c) (hC : 0≤C)
    (grow : ∀ n,q*R n≤R (n+1)) (step : ∀ n,R (n+1)≤Q*R n)
    (size : ∀ n,c*R n≤(layers n).card ∧ ((layers n).card:ℝ)≤C*R n)
    {n x : ℕ} (np : 0<n) (nlo : lo n≤x) (nhi : x<lo (n+1)) :
    (∀ y,y∈upto layers n x ↔ y≤x ∧ ∃ j,y∈layers j) ∧
    (c/Q)*R n≤(upto layers n x).card ∧
    ((upto layers n x).card:ℝ)≤(C*q/(q-1))*R n := by
  have mono : Monotone lo := monotone_nat_of_le_succ fun k => ((box k).trans (gap k).le)
  refine ⟨layer_reduction layers lo mono (fun k z hz => (inside k z hz).1) nhi,?_,?_⟩
  · let m := n-1
    have mn : m+1=n := by dsimp [m]; omega
    have sub : layers m⊆upto layers n x := by
      intro z hz
      have zy := (inside m z hz).2
      refine mem_filter.mpr ⟨mem_biUnion.mpr ⟨m,mem_range.mpr (by dsimp [m]; omega),hz⟩,?_⟩
      exact zy.trans ((mn ▸ (gap m).le).trans nlo)
    have cm : ((layers m).card:ℝ)≤(upto layers n x).card := Nat.cast_le.mpr (card_le_card sub)
    have rg := step m
    rw [mn] at rg
    have s := mul_le_mul_of_nonneg_left rg (div_nonneg hc hQ.le)
    have e : c/Q*(Q*R m)=c*R m := by field_simp
    rw [e] at s
    exact s.trans ((size m).1.trans cm)
  · have cu : (upto layers n x).card≤∑ j∈range (n+1),(layers j).card :=
      (card_filter_le _ _).trans card_biUnion_le
    have q1 : ((upto layers n x).card:ℝ)≤∑ j∈range (n+1),((layers j).card:ℝ) := by exact_mod_cast cu
    have q2 : (∑ j∈range (n+1),((layers j).card:ℝ))≤∑ j∈range (n+1),C*R j :=
      sum_le_sum fun j _ => (size j).2
    rw [←mul_sum] at q2
    have h := mul_le_mul_of_nonneg_left (geometric_sum R R0 hq grow n) hC
    convert q1.trans (q2.trans h) using 1; ring

def exponent : ℝ := Real.sqrt 2-1
def logPrice (σ : ℝ) : ℝ := 1+σ+exponent-3*(1+σ)/(3+2*Real.sqrt 2)

theorem logPrice_zero : logPrice 0=7*Real.sqrt 2-9 := by
  have q := Real.sq_sqrt (by norm_num : (0:ℝ)≤2)
  have den : (3:ℝ)+2*Real.sqrt 2≠0 := by positivity
  unfold logPrice exponent
  field_simp
  nlinarith only [q]

theorem logPrice_one : logPrice 1=13*Real.sqrt 2-17 := by
  have q := Real.sq_sqrt (by norm_num : (0:ℝ)≤2)
  have den : (3:ℝ)+2*Real.sqrt 2≠0 := by positivity
  unfold logPrice exponent
  field_simp
  nlinarith only [q]


def proxy (c β : ℝ) (n : ℕ) : ℝ := ((2:ℝ)^(n:ℕ))^c * (n:ℝ)^(c-β)

theorem proxy_identity {c β x : ℝ} {n : ℕ} (np : 0<n) (x1 : 1<x) :
    x^c/(log x)^β =
      proxy c β n * ((x/((n:ℝ)*2^n))^c / ((log x)/(n:ℝ))^β) := by
  have n0 : (0:ℝ)<n := by exact_mod_cast np
  have l0 : 0<log x := log_pos x1
  let u := x/((n:ℝ)*2^n)
  let v := log x/(n:ℝ)
  have u0 : 0<u := by dsimp [u]; positivity
  have v0 : 0<v := by dsimp [v]; positivity
  have ux : ((n:ℝ)*2^n)*u=x := by dsimp [u]; field_simp
  have vx : (n:ℝ)*v=log x := by dsimp [v]; field_simp
  have ex : x^c=(n:ℝ)^c*((2:ℝ)^n)^c*u^c := by
    rw [←ux,mul_rpow (by positivity) u0.le,mul_rpow n0.le (by positivity)]
  have ey : (log x)^β=(n:ℝ)^β*v^β := by rw [←vx,mul_rpow n0.le v0.le]
  rw [ex,ey]
  change _ = proxy c β n*(u^c/v^β)
  unfold proxy
  rw [rpow_sub n0]
  have nz : (n:ℝ)^β≠0 := (rpow_pos_of_pos n0 _).ne'
  have vz : v^β≠0 := (rpow_pos_of_pos v0 _).ne'
  field_simp

/-- Height comparability n2ⁿ≤x≤A n2ⁿ yields explicit universal
constant factors in the manuscript's conversion to x^c/(log x)^β. -/
theorem convert_height {c β A x : ℝ} {n : ℕ} (np : 0<n) (c0 : 0≤c) (β0 : 0≤β)
    (A1 : 1≤A) (low : (n:ℝ)*2^n≤x) (up : x≤A*((n:ℝ)*2^n)) :
    ((1:ℝ)/(log 2+1+log A)^β)*proxy c β n ≤ x^c/(log x)^β ∧
      x^c/(log x)^β ≤ (A^c/(log 2)^β)*proxy c β n := by
  have n0 : (0:ℝ)<n := by exact_mod_cast np
  have n1 : (1:ℝ)≤n := by exact_mod_cast np
  have pow2 : 1<(2:ℝ)^n := one_lt_pow₀ (by norm_num) (Nat.ne_of_gt np)
  have x1 : 1<x := pow2.trans_le ((le_mul_of_one_le_left (by positivity) n1).trans low)
  have hLp : 0<log 2 := log_pos (by norm_num)
  let H := ((n:ℝ)*2^n)
  have a0 : 0<A := zero_lt_one.trans_le A1
  have h0 : 0<H := by dsimp [H]; positivity
  let u := x/H
  let v := log x/(n:ℝ)
  have ulo : 1≤u := (le_div_iff₀ h0).mpr (by simpa using low)
  have uhi : u≤A := (div_le_iff₀ h0).mpr up
  have vlo : log 2≤v := by
    have h := (log_le_log h0 low)
    rw [show H=(n:ℝ)*2^n from rfl,log_mul n0.ne' (by positivity),log_pow] at h
    apply (le_div_iff₀ n0).mpr
    linarith [log_nonneg n1]
  have vhi : v≤log 2+1+log A := by
    have h := log_le_log (zero_lt_one.trans x1) up
    rw [log_mul a0.ne' h0.ne',show H=(n:ℝ)*2^n from rfl,log_mul n0.ne' (by positivity),log_pow] at h
    have ca : 0≤log A := log_nonneg A1
    have cn : log (n:ℝ)≤n-1 := log_le_sub_one_of_pos n0
    apply (div_le_iff₀ n0).mpr
    nlinarith only [h,cn,mul_nonneg ca (sub_nonneg.mpr n1)]
  have vp := hLp.trans_le vlo
  have lg := rpow_pos_of_pos hLp β
  have vg := rpow_pos_of_pos vp β
  have xg := rpow_pos_of_pos (vp.trans_le vhi) β
  have cu : (1:ℝ)≤u^c := by
    simpa using rpow_le_rpow (by norm_num : (0:ℝ)≤1) ulo c0
  have au := rpow_le_rpow (zero_le_one.trans ulo) uhi c0
  have lv := rpow_le_rpow hLp.le vlo β0
  have vu := rpow_le_rpow vp.le vhi β0
  have pro : 0≤proxy c β n := by unfold proxy; positivity
  rw [proxy_identity np x1]
  change _≤proxy c β n*(u^c/v^β) ∧ proxy c β n*(u^c/v^β)≤_
  constructor
  · have f : (1:ℝ)/(log 2+1+log A)^β≤u^c/v^β :=
      (one_div_le_one_div_of_le vg vu).trans (div_le_div_of_nonneg_right cu vg.le)
    simpa only [mul_comm (proxy c β n)] using mul_le_mul_of_nonneg_left f pro
  · have f : u^c/v^β≤A^c/(log 2)^β :=
      div_le_div₀ (by positivity) au lg lv
    simpa only [mul_comm (proxy c β n)] using mul_le_mul_of_nonneg_left f pro


theorem proxy_ratio {c β : ℝ}
    (cl : (3:ℝ)/8≤c) (ch : c≤(1:ℝ)/2) (pl : -2≤c-β) (ph : c-β≤0)
    {n : ℕ} (hn : 8≤n) :
    2*proxy c β n≤proxy c β (n+8) ∧ proxy c β (n+8)≤16*proxy c β n := by
  have n0 : (0:ℝ)<n := by exact_mod_cast (show 0<n by omega)
  let t := ((n:ℝ)+8)/n
  have tt : (n:ℝ)*t=n+8 := by dsimp [t]; field_simp
  have t1 : 1≤t := (le_div_iff₀ n0).mpr (by linarith)
  have t2 : t≤2 := (div_le_iff₀ n0).mpr (by linarith [show (8:ℝ)≤n by exact_mod_cast hn])
  have tp : 0<t := zero_lt_one.trans_le t1
  let p := c-β
  have f0 : 0≤t^p := rpow_nonneg tp.le _
  have fl : (1:ℝ)/4≤t^p := by
    have e : t^(-(2:ℝ))=1/t^2 := by rw [rpow_neg tp.le, rpow_ofNat,one_div]
    have lo : 1/4 ≤ 1/t^2 := one_div_le_one_div_of_le (by positivity)
      (by nlinarith [sq_nonneg (t-2)])
    exact lo.trans (e ▸ rpow_le_rpow_of_exponent_le t1 pl)
  have fh : t^p≤1 := by
    simpa using rpow_le_rpow_of_exponent_le t1 ph
  have e : ((2:ℝ)^8)^c=(2:ℝ)^((8:ℝ)*c) := by
    rw [rpow_mul (by norm_num),rpow_ofNat]
  have el : 8≤((2:ℝ)^8)^c := by
    rw [e,show (8:ℝ)=(2:ℝ)^(3:ℝ) from by norm_num [rpow_ofNat]]
    apply rpow_le_rpow_of_exponent_le (by norm_num)
    linarith
  have eh : ((2:ℝ)^8)^c≤16 := by
    rw [e,show (16:ℝ)=(2:ℝ)^(4:ℝ) from by norm_num [rpow_ofNat]]
    apply rpow_le_rpow_of_exponent_le (by norm_num)
    linarith
  have ep : proxy c β (n+8)=proxy c β n*(((2:ℝ)^8)^c*t^p) := by
    unfold proxy
    rw [pow_add,mul_rpow (by positivity) (by positivity)]
    push_cast
    rw [←tt,mul_rpow n0.le tp.le]
    ring
  have sign : 0≤proxy c β n := by unfold proxy; positivity
  rw [ep]
  constructor
  · have h : (2:ℝ)≤((2:ℝ)^8)^c*t^p := by
      have e := mul_le_mul el fl (by positivity : (0:ℝ)≤1/4) (by positivity : 0≤((2:ℝ)^8)^c)
      exact (show (2:ℝ)=8*(1/4) by norm_num).le.trans e
    simpa only [mul_comm (2:ℝ)] using mul_le_mul_of_nonneg_left h sign
  · have h : ((2:ℝ)^8)^c*t^p≤16 := by
      have e := mul_le_mul eh fh f0 (by norm_num : (0:ℝ)≤16)
      linarith
    simpa only [mul_comm (16:ℝ)] using mul_le_mul_of_nonneg_left h sign

theorem exponent_bounds : (3:ℝ)/8≤exponent ∧ exponent≤(1:ℝ)/2 := by
  have sq := Real.sq_sqrt (by norm_num : (0:ℝ)≤2)
  have n := Real.sqrt_nonneg 2
  unfold exponent
  constructor
  · by_contra! bad
    nlinarith only [sq,n,bad]
  · by_contra! bad
    nlinarith only [sq,n,bad]

theorem logPrice_bounds (σ : ℝ) (hσ : σ=0 ∨ σ=1) :
    0≤logPrice σ ∧ -2≤exponent-logPrice σ ∧ exponent-logPrice σ≤0 := by
  have sq := Real.sq_sqrt (by norm_num : (0:ℝ)≤2)
  have n := Real.sqrt_nonneg 2
  unfold exponent
  rcases hσ with rfl|rfl
  · rw [logPrice_zero]
    exact ⟨by nlinarith,by nlinarith,by nlinarith⟩
  · rw [logPrice_one]
    exact ⟨by nlinarith,by nlinarith,by nlinarith⟩


def height (n : ℕ) : ℝ := (n:ℝ)*2^n

private theorem height_step {n : ℕ} (hn : 8≤n) :
    height (n+8)≤512*height n := by
  have n8 : (8:ℝ)≤n := by exact_mod_cast hn
  have p0 : (0:ℝ)≤(2:ℝ)^n := by positivity
  unfold height
  rw [pow_add]
  push_cast
  norm_num
  nlinarith only [mul_nonneg (sub_nonneg.mpr n8) p0]

/-- Once the manuscript's layer realization and sizes are proved,
the logarithmic count follows for every sufficiently large integer
cutoff, not merely at the layer heights. This theorem does not
supply the analytic realization of the layers. -/
theorem count_realized (σ : ℝ) (hσ : σ=0 ∨ σ=1) (n₀ : ℕ) (n8 : 8≤n₀)
    (A c C : ℝ) (A1 : 1≤A) (cp : 0<c) (Cp : 0<C)
    (layers : ℕ→Finset ℕ) (lo hi : ℕ→ℕ)
    (box : ∀ k,lo k≤hi k) (gap : ∀ k,hi k<lo (k+1))
    (inside : ∀ k z,z∈layers k → lo k≤z ∧ z≤hi k)
    (heights : ∀ k,height (n₀+8*k)≤(lo k:ℝ) ∧ (hi k:ℝ)≤A*height (n₀+8*k))
    (sizes : ∀ k,c*proxy exponent (logPrice σ) (n₀+8*k)≤(layers k).card ∧
      ((layers k).card:ℝ)≤C*proxy exponent (logPrice σ) (n₀+8*k)) :
    ∃ l u : ℝ,0<l ∧ 0<u ∧ ∀ x≥lo 1,∃ S : Finset ℕ,
      (∀ z,z∈S ↔ z≤x ∧ ∃ j,z∈layers j) ∧
      l*((x:ℝ)^exponent/(log x)^logPrice σ)≤S.card ∧
      (S.card:ℝ)≤u*((x:ℝ)^exponent/(log x)^logPrice σ) := by
  classical
  let β := logPrice σ
  let R := fun k => proxy exponent β (n₀+8*k)
  obtain ⟨e1,e2⟩ := exponent_bounds
  obtain ⟨β0,p0,p1⟩ := logPrice_bounds σ hσ
  have e0 : 0≤exponent := by linarith
  have R0 (n : ℕ) : 0≤R n := by unfold R proxy; positivity
  have ratios (n : ℕ) : 2*R n≤R (n+1) ∧ R (n+1)≤16*R n := by
    have h := proxy_ratio e1 e2 p0 p1 (show 8≤n₀+8*n by omega)
    change 2*R n≤proxy exponent β ((n₀+8*n)+8) ∧
      proxy exponent β ((n₀+8*n)+8)≤16*R n at h
    simpa only [show n₀+8*n+8=n₀+8*(n+1) by omega] using h
  have mono : Monotone lo := monotone_nat_of_le_succ fun k => (box k).trans (gap k).le
  let U := A*512
  have U1 : 1≤U := by dsimp [U]; linarith
  have log2p : 0<log 2 := log_pos (by norm_num)
  let a := 1/(log 2+1+log U)^β
  let b := U^exponent/(log 2)^β
  have ap : 0<a := by
    have h : 0≤log U := log_nonneg U1
    have g : 0<log 2+1+log U := by linarith
    dsimp [a]
    positivity
  have bp : 0<b := by dsimp [b]; positivity
  refine ⟨(c/16)/b,2*C/a,by positivity,by positivity,fun x hx => ?_⟩
  have find : ∃ j,x<lo j := by
    refine ⟨x+1,?_⟩
    have h0 : ((x+1:ℕ):ℝ)≤((n₀+8*(x+1):ℕ):ℝ) := by exact_mod_cast (show x+1≤n₀+8*(x+1) by omega)
    have nb : 1≤(2:ℝ)^(n₀+8*(x+1)) := one_le_pow₀ (by norm_num)
    have nd : ((n₀+8*(x+1):ℕ):ℝ)≤height (n₀+8*(x+1)) := by
      unfold height
      exact le_mul_of_one_le_right (by positivity) nb
    have h := h0.trans (nd.trans (heights (x+1)).1)
    exact_mod_cast (show (x:ℝ)<lo (x+1) by push_cast at h; linarith)
  let k := Nat.find find
  have kh : x<lo k := Nat.find_spec find
  have k2 : 2≤k := by
    by_contra! d
    exact kh.not_ge ((mono (show k≤1 by omega)).trans hx)
  let n := k-1
  have nk : n+1=k := by dsimp [n]; omega
  have np : 0<n := by dsimp [n]; omega
  have nlo : lo n≤x := by
    by_contra! e
    exact (show n<k by omega).not_ge (Nat.find_min' find e)
  have nhi : x<lo (n+1) := nk.symm ▸ kh
  obtain ⟨rep,lc,uc⟩ := count_sandwich layers lo hi inside gap box R R0
    (by norm_num : (1:ℝ)<2) (by norm_num : (0:ℝ)<16) cp.le Cp.le
    (fun n => (ratios n).1) (fun n => (ratios n).2) sizes np nlo nhi
  let p := n₀+8*n
  have np8 : 8≤p := by dsimp [p]; omega
  have hp : 0<p := by omega
  have hlo : height p≤x := (heights n).1.trans (by exact_mod_cast nlo)
  have hhi : (x:ℝ)≤U*height p := by
    have e := (heights (n+1)).2
    have d : n₀+8*(n+1)=p+8 := by dsimp [p]; omega
    rw [d] at e
    have xh : (x:ℝ)≤hi (n+1) := by exact_mod_cast nhi.le.trans (box _)
    exact (xh.trans e).trans (by simpa only [U,mul_assoc] using mul_le_mul_of_nonneg_left (height_step np8) (zero_le_one.trans A1))
  obtain ⟨l,u⟩ := convert_height hp e0 β0 U1 hlo hhi
  change a*R n≤(x:ℝ)^exponent/(log x)^β at l
  change (x:ℝ)^exponent/(log x)^β≤b*R n at u
  refine ⟨upto layers n x,rep,?_,?_⟩
  · have g := mul_le_mul_of_nonneg_left u (by positivity : 0≤(c/16)/b)
    have e : ((c/16)/b)*(b*R n)=c/16*R n := by field_simp
    exact (g.trans_eq e).trans lc
  · have g := mul_le_mul_of_nonneg_left l (by positivity : 0≤2*C/a)
    have e : (2*C/a)*(a*R n)=2*C*R n := by field_simp
    rw [e] at g
    have h : C*2/(2-1)=2*C := by ring
    rw [h] at uc
    exact uc.trans g


/-- The actual power-of-three encoding has the height window used in
the counting theorem. All constants work for both shift choices. -/
theorem encoded_window {n b t : ℕ} (n0 : 0<n) (hb : b<2^n) (ht : t<2^n) :
    30*n*2^n≤LevelTests.levelPoint n b t ∧
      LevelTests.levelPoint n b t<180*n*2^n := by
  obtain ⟨lo,hi⟩ := LevelTests.level_bounds n0 hb ht
  have low := Nat.mul_le_mul_left 2 (LevelTests.marker_lower n)
  have upper := Nat.mul_le_mul_left 4 (LevelTests.marker_upper n0).le
  exact ⟨(show 30*n*2^n≤2*LevelTests.marker n*2^n from by
    have h := Nat.mul_le_mul_right (2^n) low
    nlinarith only [h]).trans lo,
    hi.trans_le (show 4*LevelTests.marker n*2^n≤180*n*2^n from by
      have h := Nat.mul_le_mul_right (2^n) upper
      nlinarith only [h])⟩

/-- Growth for the *encoded*, already realized sets of layer size
Rₙ up to constants. Inputs remain precisely the unformalized output
of the paper's sieving and collision deletion. -/
theorem count_encoded (σ : ℝ) (hσ : σ=0 ∨ σ=1) (n₀ : ℕ) (n8 : 8≤n₀)
    (c C : ℝ) (cp : 0<c) (Cp : 0<C) (layers : ℕ→Finset ℕ)
    (points : ∀ k z,z∈layers k → ∃ b t : ℕ,
      b<2^(n₀+8*k) ∧ t<2^(n₀+8*k) ∧ z=LevelTests.levelPoint (n₀+8*k) b t)
    (sizes : ∀ k,c*proxy exponent (logPrice σ) (n₀+8*k)≤(layers k).card ∧
      ((layers k).card:ℝ)≤C*proxy exponent (logPrice σ) (n₀+8*k)) :
    ∃ l u : ℝ,0<l ∧ 0<u ∧ ∃ X : ℕ,∀ x≥X,∃ S : Finset ℕ,
      (∀ z,z∈S ↔ z≤x ∧ ∃ j,z∈layers j) ∧
      l*((x:ℝ)^exponent/(log x)^logPrice σ)≤S.card ∧
      (S.card:ℝ)≤u*((x:ℝ)^exponent/(log x)^logPrice σ) := by
  let lo : ℕ→ℕ := fun k => 30*(n₀+8*k)*2^(n₀+8*k)
  let hi : ℕ→ℕ := fun k => 180*(n₀+8*k)*2^(n₀+8*k)
  have box (k : ℕ) : lo k≤hi k := by
    dsimp [lo,hi]
    exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by decide : 30≤180))
  have gap (k : ℕ) : hi k<lo (k+1) := by
    dsimp [lo,hi]
    have pw : (2:ℕ)^(n₀+8*k+8)=2^(n₀+8*k)*2^8 := pow_add _ _ _
    rw [show n₀+8*(k+1)=n₀+8*k+8 by omega,pw]
    calc
      _ < (30*(n₀+8*k+8)*2^8)*2^(n₀+8*k) :=
        Nat.mul_lt_mul_of_pos_right (by omega) (by positivity)
      _ = _ := by ring
  have inside (k z : ℕ) (hz : z∈layers k) : lo k≤z ∧ z≤hi k := by
    obtain ⟨b,t,e,f,rfl⟩ := points k z hz
    obtain ⟨l,u⟩ := encoded_window (by omega) e f
    exact ⟨l,u.le⟩
  have heights (k : ℕ) : height (n₀+8*k)≤(lo k:ℝ) ∧ (hi k:ℝ)≤180*height (n₀+8*k) := by
    dsimp [height,lo,hi]
    push_cast
    constructor
    · nlinarith only [mul_nonneg (show 0≤(n₀:ℝ)+8*k by positivity)
        (show (0:ℝ)≤2^(n₀+8*k) by positivity)]
    · ring_nf; rfl
  obtain ⟨l,u,lp,up,exactCount⟩ :=
    count_realized σ hσ n₀ n8 180 c C (by norm_num) cp Cp layers lo hi box gap inside heights sizes
  exact ⟨l,u,lp,up,lo 1,exactCount⟩

end SidonLog.Growth
