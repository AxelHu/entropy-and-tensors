import PrefixColours.Stability
import Mathlib.Tactic

/-! Slack in the weighted prefix certificate. The global first
appearance is used consistently across all finite prefixes. -/

noncomputable section
open Finset Filter
open scoped Topology

namespace PrefixColours.PriceSlack

variable {J : Type*} [DecidableEq J]

def birth (C : ℕ×ℕ→J) (j : J) : ℕ := by
  classical
  exact if h : ∃ n,j∈symbols C n then Nat.find h else 0

private theorem appears_iff {C : ℕ×ℕ→J} {j : J} {N : ℕ}
    (hj : j∈symbols C N) (n : ℕ) : j∈symbols C n ↔ birth C j≤n := by
  classical
  have h : ∃ n,j∈symbols C n := ⟨N,hj⟩
  unfold birth
  rw [dif_pos h]
  exact ⟨Nat.find_min' h,fun e => symbols_mono C e (Nat.find_spec h)⟩

private theorem birth_pos {C : ℕ×ℕ→J} {j : J} {N : ℕ}
    (hj : j∈symbols C N) : 0<birth C j := by
  by_contra! b
  have e := (appears_iff hj 0).mpr b
  simp [symbols,square,pts] at e

def priced (C : ℕ×ℕ→J) (x : ℕ×ℕ) : ℝ :=
  price (birth C (C x)) x.1+price (birth C (C x)) x.2

def slack (C : ℕ×ℕ→J) (x : ℕ×ℕ) : ℝ := priced C x-value x

theorem slack_nonneg {C : ℕ×ℕ→J} {N : ℕ} {x : ℕ×ℕ} (hx : x∈square N) : 0≤slack C x := by
  have hi : C x∈symbols C N := mem_image_of_mem C hx
  have hm := square_mem.mp hx
  have ht : birth C (C x)≤max x.1 x.2 := (appears_iff hi _).mp <| mem_image_of_mem C <|
    square_mem.mpr ⟨mem_Ico.mpr ⟨(mem_Ico.mp hm.1).1,by omega⟩,
      mem_Ico.mpr ⟨(mem_Ico.mp hm.2.1).1,by omega⟩,hm.2.2⟩
  dsimp [slack,priced,value,tri]
  apply sub_nonneg.mpr
  rcases lt_or_gt_of_ne hm.2.2 with ab|ba
  · rw [if_pos ab,if_neg (not_lt.mpr ab.le),add_zero]
    rw [max_eq_right ab.le] at ht
    exact cover (birth_pos hi) ht
  · rw [if_pos ba,if_neg (not_lt.mpr ba.le),zero_add,add_comm]
    rw [max_eq_left ba.le] at ht
    exact cover (birth_pos hi) ht

private theorem birth_charge {C : ℕ×ℕ→J} {j : J} {N : ℕ} (hj : j∈symbols C N) :
    charge (square N) C N j=1/(birth C j:ℝ) := by
  let t := birth C j
  have tp : 0<t := birth_pos hj
  have tN : t≤N := (appears_iff hj N).mp hj
  unfold charge
  have sm : ∑ n∈pts N, (if j∈marked (square N) C n then g n else 0)=
      ∑ n∈Ico t (N+1),g n := by
    rw [←sum_filter]
    congr 1
    ext n
    constructor
    · intro h
      obtain ⟨nh,jh⟩ := mem_filter.mp h
      have nl : n≤N := Nat.lt_succ_iff.mp (mem_Ico.mp nh).2
      rw [marked_all C nl,appears_iff hj] at jh
      exact mem_Ico.mpr ⟨jh,(mem_Ico.mp nh).2⟩
    · intro h
      obtain ⟨u,v⟩ := mem_Ico.mp h
      refine mem_filter.mpr ⟨mem_Ico.mpr ⟨by omega,v⟩,?_⟩
      rw [marked_all C (by omega),appears_iff hj]
      exact u
  rw [sm,total_g tp (by omega),Nat.cast_succ]
  change _ = 1/(t:ℝ)
  ring

theorem priced_prefix {C : ℕ×ℕ→J} (prop : separate C) (N : ℕ) :
    ∑ x∈square N,priced C x ≤
      4*((symbols C N).card*(1/((N:ℝ)+1)) + ∑ n∈pts N,(symbols C n).card*g n) := by
  let S := square N
  have proper : properOn S C := by
    intro e he f hf ef
    obtain ⟨a,b,c⟩ := square_mem.mp he
    obtain ⟨d,g,h⟩ := square_mem.mp hf
    exact prop e f (mem_Ico.mp a).1 (mem_Ico.mp b).1 c (mem_Ico.mp d).1 (mem_Ico.mp g).1 h ef
  have row (j : J) (hj : j∈symbols C N) :
      ∑ x∈(square N).filter (fun x => C x=j),priced C x ≤ 4*charge (square N) C N j := by
    let A := (square N).filter (fun x => C x=j)
    have m {x} (hx : x∈A) := mem_filter.mp hx
    have sep {x y} (hx : x∈A) (hy : y∈A) :=
      proper x (m hx).1 y (m hy).1 ((m hx).2.trans (m hy).2.symm)
    have rt := endpoint_price (birth_pos hj) Prod.fst (S:=A) (fun _ hx _ hy => (sep hx hy).1)
      (fun x hx => (square_mem.mp (m hx).1).1)
    have ct := endpoint_price (birth_pos hj) Prod.snd (S:=A) (fun _ hx _ hy => (sep hx hy).2)
      (fun x hx => (square_mem.mp (m hx).1).2.1)
    have e : (∑ x∈A,priced C x) =
        (∑ x∈A,price (birth C j) x.1)+(∑ x∈A,price (birth C j) x.2) := by
      rw [←sum_add_distrib]
      exact sum_congr rfl (fun x hx => by simp only [priced,(m hx).2])
    change (∑ x∈A,priced C x)≤_
    rw [e,birth_charge hj]
    linarith
  have h := sum_le_sum (s := symbols C N) row
  have img : ∀ x∈square N, C x∈symbols C N := fun x hx => mem_image_of_mem C hx
  rw [sum_fiberwise_of_maps_to img,←mul_sum,←marked_all C (n:=N) (N:=N) le_rfl,charge_total] at h
  have eq : ∑ n∈pts N,(marked (square N) C n).card*g n =
      ∑ n∈pts N,(symbols C n).card*g n :=
    sum_congr rfl fun n hn => by rw [marked_all C (by have u := (mem_Ico.mp hn).2; omega)]
  rw [marked_all C le_rfl,eq] at h
  exact h

theorem bounded_prefix_slack {C : ℕ×ℕ→J} (prop : separate C)
    {c : ℝ} (hc : 0≤c)
    (cap : ∀ n,((symbols C n).card:ℝ)≤Real.sqrt 2*n+c) (N : ℕ) :
    ∑ x∈square N,slack C x ≤ 8+4*(Real.sqrt 2+2*c) := by
  simp only [slack,sum_sub_distrib]
  have cp := cost_ceiling (r:=Real.sqrt 2) (c:=c) (f:=fun n => (symbols C n).card)
    (Real.sqrt_nonneg _) hc cap N
  have up := priced_prefix prop N
  have down := value_total N
  linarith


/-- A uniformly bounded nonnegative prefix sum has arbitrarily
small tails, so uniform j⁻² overpayment on a family of failures
rules out a quadratic number of them. -/
theorem exceptions {C : ℕ×ℕ→J} {B : ℝ}
    (bound : ∀ N,∑ x∈square N,slack C x≤B)
    (bad : ℕ×ℕ→Prop) [DecidablePred bad]
    {δ : ℝ} (dp : 0<δ) {m : ℕ}
    (lb : ∀ x, 0<x.1 → 0<x.2 → x.1≠x.2 → m<max x.1 x.2 → bad x →
      δ/((max x.1 x.2:ℕ):ℝ)^2≤slack C x)
    (ε : ℝ) (ep : 0<ε) :
    ∃ R,∀ N≥R, (((square N).filter bad).card:ℝ)≤ε*(N:ℝ)^2 := by
  let A (n : ℕ) := ∑ x∈square n,slack C x
  let T := Set.range A
  have ne : T.Nonempty := ⟨A 0,Set.mem_range_self _⟩
  have bdd : BddAbove T := ⟨B,fun x hx => by obtain ⟨n,rfl⟩ := hx; exact bound n⟩
  obtain ⟨u,⟨M,rfl⟩,hm⟩ := exists_lt_of_lt_csSup ne (sub_lt_self _ (show 0<δ*ε/2 by positivity))
  let K := max m M
  have mono : Monotone A := by
    intro i j h
    exact sum_le_sum_of_subset_of_nonneg (square_mono h) (fun x hx _ => slack_nonneg hx)
  have tend (N : ℕ) (hN : K≤N) :
      ∑ x∈square N \ square K,slack C x < δ*ε/2 := by
    rw [sum_sdiff_eq_sub (square_mono hN)]
    have hn : A N≤sSup T := le_csSup bdd (Set.mem_range_self N)
    have hk : A M≤A K := mono (le_max_right _ _)
    change A N-A K<_
    linarith
  obtain ⟨r,gr⟩ := exists_nat_gt (2*((square K).card:ℝ)/ε)
  refine ⟨max (K+1) r,fun N nN => ?_⟩
  have hKN : K≤N := (Nat.le_succ K).trans ((le_max_left _ _).trans nN)
  have N0 : (0:ℝ)<N := by exact_mod_cast (show 0<N by omega)
  let S := (square N).filter bad
  let U := (square N \ square K).filter bad
  have US : U⊆S := fun x hx => mem_filter.mpr ⟨(mem_sdiff.mp (mem_filter.mp hx).1).1,(mem_filter.mp hx).2⟩
  have rest : S \ U⊆square K := by
    intro x hx
    rcases mem_sdiff.mp hx with ⟨hx,hU⟩
    by_contra! no
    exact hU (mem_filter.mpr ⟨mem_sdiff.mpr ⟨(mem_filter.mp hx).1,no⟩,(mem_filter.mp hx).2⟩)
  have ccount : S.card≤(square K).card+U.card := by
    have tt := card_le_card rest
    rw [card_sdiff_of_subset US] at tt
    omega
  have low : (U.card:ℝ)*(δ/(N:ℝ)^2) ≤ ∑ x∈square N \ square K,slack C x := by
    rw [←nsmul_eq_mul,←sum_const]
    apply le_trans (sum_le_sum (s:=U) ?_)
      (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun x hx _ => slack_nonneg (mem_sdiff.mp hx).1))
    intro x hx
    obtain ⟨uo,b⟩ := mem_filter.mp hx
    obtain ⟨qn,nK⟩ := mem_sdiff.mp uo
    obtain ⟨xa,xb,neq⟩ := square_mem.mp qn
    have xp := (mem_Ico.mp xa).1
    have yp := (mem_Ico.mp xb).1
    have mk : K<max x.1 x.2 := by
      by_contra! h
      exact nK (square_mem.mpr ⟨mem_Ico.mpr ⟨xp,by omega⟩,mem_Ico.mpr ⟨yp,by omega⟩,neq⟩)
    have high : max x.1 x.2≤N := by
      have a := (mem_Ico.mp xa).2
      have b := (mem_Ico.mp xb).2
      omega
    exact (div_le_div_of_nonneg_left dp.le (by positivity) (by exact_mod_cast Nat.pow_le_pow_left high 2)).trans
      (lb x xp yp neq ((le_max_left _ _).trans_lt mk) b)
  have nn : 0<(N:ℝ)^2 := by positivity
  have tu : (U.card:ℝ)<ε*(N:ℝ)^2/2 := by
    have hi := low.trans_lt (tend N hKN)
    rw [←mul_div_assoc,div_lt_iff₀ nn] at hi
    rw [mul_comm (U.card:ℝ) δ,show δ*ε/2*(N:ℝ)^2=δ*(ε*(N:ℝ)^2/2) by ring] at hi
    exact lt_of_mul_lt_mul_left hi dp.le
  have a : ((square K).card:ℝ)≤ε*(N:ℝ)^2/2 := by
    have hrN : (r:ℝ)≤N := by exact_mod_cast (le_max_right _ _).trans nN
    have h := (div_lt_iff₀ ep).mp gr
    have hq : (N:ℝ)≤(N:ℝ)^2 := by
      have hn' : (1:ℝ)≤N := by exact_mod_cast (show 1≤N by omega)
      nlinarith
    nlinarith only [h,mul_le_mul_of_nonneg_right (hrN.trans hq) ep.le]
  have ccount' : (S.card:ℝ)≤((square K).card:ℝ)+(U.card:ℝ) := by exact_mod_cast ccount
  linarith



section Numeric

private theorem inverse_square_upper {i : ℕ} (ip : 0 < i) : g i ≤ 1/(i:ℝ)^2 := by
  unfold g
  have ii : (0:ℝ) < i := by exact_mod_cast ip
  apply one_div_le_one_div_of_le (by positivity)
  nlinarith

private theorem inverse_square_lower {i : ℕ} (ip : 0 < i) {u : ℝ}
    (hi : u*((i:ℝ)+1) ≤ i) : u/(i:ℝ)^2 ≤ g i := by
  unfold g
  have ii : (0:ℝ) < i := by exact_mod_cast ip
  apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
  have h := mul_le_mul_of_nonneg_right hi ii.le
  nlinarith only [h]

private theorem small_fee {i t : ℕ} (ip : 0 < i) (tp : 0 < t) {b : ℝ}
    (bp : 0 < b) (bt : b*i ≤ t) : fee t ≤ (1/(2*b^2))/(i:ℝ)^2 := by
  unfold fee
  rw [div_div]
  have ii : (0:ℝ) < i := by exact_mod_cast ip
  have tt : (0:ℝ) < t := by exact_mod_cast tp
  apply one_div_le_one_div_of_le (by positivity)
  have h := pow_le_pow_left₀ (by positivity : 0 ≤ b*(i:ℝ)) bt 2
  nlinarith only [h]

private theorem large_fee {j t : ℕ} (jp : 0 < j) (tp : 0 < t) {b : ℝ}
    (bt : (t:ℝ) ≤ b*j) : (1/(2*b^2))/(j:ℝ)^2 ≤ fee t := by
  unfold fee
  rw [div_div]
  have jj : (0:ℝ) < j := by exact_mod_cast jp
  have tt : (0:ℝ) < t := by exact_mod_cast tp
  apply one_div_le_one_div_of_le (by positivity)
  have h := pow_le_pow_left₀ tt.le bt 2
  nlinarith only [h]

private theorem far_weight {i j : ℕ} (ip : 0 < i) (jp : 0 < j) {s u : ℝ}
    (sp : 0 < s) (hi : s*i ≤ j) (hj : u*((j:ℝ)+s) ≤ j) :
    (u*s^2)/(j:ℝ)^2 ≤ g i := by
  have ii : (0:ℝ) < i := by exact_mod_cast ip
  have jj : (0:ℝ) < j := by exact_mod_cast jp
  have h₁ : (i:ℝ) ≤ j/s := (le_div_iff₀ sp).mpr (by simpa [mul_comm] using hi)
  calc
    _ ≤ 1/(((j:ℝ)/s)*(j/s+1)) := by
      apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
      field_simp
      -- clear denominators; this is exactly the threshold assumption
      nlinarith only [hj]
    _ ≤ g i := by
      unfold g
      exact one_div_le_one_div_of_le (by positivity) (mul_le_mul h₁ (by linarith) (by positivity) (by positivity))

def violates (ε : ℝ) (i j t : ℕ) : Prop :=
  (((j:ℝ) ≤ (Real.sqrt 2-ε)*i) ∧ (1/2+ε)*i < t) ∨
  (((Real.sqrt 2+ε)*i ≤ j) ∧ (t ≤ i ∨ (t:ℝ) < (1/2-ε)*j))

/-- Every late violation has a fixed positive multiple of j⁻²
slack. The constants are uniform in the smaller endpoint and birth. -/
theorem weighted_failure {ε : ℝ} (ep : 0 < ε) (el : ε < 1/10) :
    ∃ δ : ℝ,0 < δ ∧ ∃ m : ℕ, ∀ i j t : ℕ, 0 < i → i < j → m < j →
      0 < t → t ≤ j → violates ε i j t →
      δ/(j:ℝ)^2 ≤ price t i+price t j-weight i j := by
  let r := Real.sqrt 2
  let s := r-ε
  let S := r+ε
  let b := (1:ℝ)/2+ε
  let B := (1:ℝ)/2-ε
  have rr : r^2=2 := Real.sq_sqrt (by norm_num)
  have r0 : 0 ≤ r := Real.sqrt_nonneg _
  have r1 : 1 < r := by nlinarith
  have sp : 0 < s := by dsimp [s]; linarith
  have Sp : 0 < S := by dsimp [S]; linarith
  have bp : 0 < b := by dsimp [b]; linarith
  have Bp : 0 < B := by dsimp [B]; linarith
  let a := 1/(2*b^2)
  let A := 1/(2*B^2)
  have slo : s^2 < 2 := by
    have h : s^2 < r^2 := pow_lt_pow_left₀ (by dsimp [s]; linarith) sp.le (by decide : 2≠0)
    linarith
  have Shi : 2 < S^2 := by
    have h : r^2 < S^2 := pow_lt_pow_left₀ (by dsimp [S]; linarith) r0 (by decide : 2≠0)
    linarith
  have alo : a < 2 := by
    dsimp [a]
    apply (div_lt_iff₀ (by positivity)).mpr
    have h : (1/2:ℝ)^2 < b^2 := pow_lt_pow_left₀ (by dsimp [b]; linarith) (by norm_num) (by decide : 2≠0)
    nlinarith
  have Ahi : 2 < A := by
    dsimp [A]
    apply (lt_div_iff₀ (by positivity)).mpr
    have h : B^2 < (1/2:ℝ)^2 := pow_lt_pow_left₀ (by dsimp [B]; linarith) Bp.le (by decide : 2≠0)
    nlinarith
  have high : max (max (s^2/2) (a/2)) (2/S^2) < 1 :=
    max_lt (max_lt (by linarith) (by linarith)) ((div_lt_iff₀ (by positivity)).mpr (by linarith))
  obtain ⟨u,ulo,uhi⟩ := exists_between high
  have u0 : 0 < u := by
    have h := (le_max_right (max (s^2/2) (a/2)) (2/S^2)).trans_lt ulo
    have p : 0 < (2:ℝ)/S^2 := by positivity
    exact p.trans h
  have c1 : 0 < 2*u-s^2 := by
    linarith [(le_max_left (s^2/2) (a/2)).trans ((le_max_left _ _).trans ulo.le),
      (lt_of_le_of_lt ((le_max_left (s^2/2) (a/2)).trans (le_max_left _ _)) ulo)]
  have c2 : 0 < 2*u-a := by
    linarith [(lt_of_le_of_lt ((le_max_right (s^2/2) (a/2)).trans (le_max_left _ _)) ulo)]
  have c3 : 0 < u*S^2-2 := by
    have h := (div_lt_iff₀ (by positivity : 0 < S^2)).mp ((le_max_right _ _).trans_lt ulo)
    linarith
  let δ := min (min (2*u-s^2) (2*u-a)) (min (u*S^2-2) (A-2))
  have δp : 0 < δ := lt_min (lt_min c1 c2) (lt_min c3 (by linarith))
  obtain ⟨m,hm⟩ := exists_nat_gt (u*(S+1)/(1-u))
  refine ⟨δ,δp,m,fun i j t ip ij jm tp tj vv => ?_⟩
  have jp := ip.trans ij
  have ii : (0:ℝ) < i := by exact_mod_cast ip
  have jj : (0:ℝ) < j := by exact_mod_cast jp
  have ij' : (i:ℝ) ≤ j := by exact_mod_cast ij.le
  have mb : u*(S+1) < (j:ℝ)*(1-u) := by
    have q := (div_lt_iff₀ (by linarith : 0 < 1-u)).mp hm
    exact q.trans_le (mul_le_mul_of_nonneg_right (by exact_mod_cast jm.le) (by linarith))
  have uj : u*((j:ℝ)+1) ≤ j := by nlinarith [mul_pos u0 Sp]
  have hjlow := inverse_square_lower jp uj
  have gjup := inverse_square_upper jp
  have δi : δ/(j:ℝ)^2 ≤ δ/(i:ℝ)^2 :=
    div_le_div_of_nonneg_left δp.le (by positivity) (by exact_mod_cast Nat.pow_le_pow_left ij.le 2)
  have coverj := late tp tj
  unfold violates at vv
  rcases vv with ⟨near,late₁⟩|⟨far,early⟩
  · change (j:ℝ) ≤ s*i at near
    change b*i < t at late₁
    by_cases it : i < t
    · have si := pow_le_pow_left₀ jj.le near 2
      have ugi : g i ≤ s^2/(j:ℝ)^2 :=
        (inverse_square_upper ip).trans ((div_le_div_iff₀ (by positivity) (by positivity)).mpr (by nlinarith only [si]))
      have d : δ ≤ 2*u-s^2 := (min_le_left _ _).trans (min_le_left _ _)
      have hδ := div_le_div_of_nonneg_right d (by positivity : 0 ≤ (j:ℝ)^2)
      have hti : price t i=fee t := if_pos it
      unfold weight
      rw [hti]
      linarith [min_le_left (g i) (2*g j),sub_div (2*u) (s^2) ((j:ℝ)^2),mul_div_assoc 2 u ((j:ℝ)^2)]
    · have ti := not_lt.mp it
      have sb : s ≤ S+1 := by dsimp [s,S]; linarith
      have ui : u*((i:ℝ)+1) ≤ i := by
        have hjs := mul_le_mul_of_nonneg_right near (by linarith : 0 ≤ 1-u)
        have hs : u*s ≤ u*(S+1) := mul_le_mul_of_nonneg_left sb u0.le
        have q : u*s ≤ s*(i*(1-u)) := by nlinarith only [hjs,mb,hs]
        have qo := (mul_le_mul_iff_right₀ sp).mp (show s*u ≤ s*(i*(1-u)) by simpa [mul_comm _ s] using q)
        nlinarith only [qo]
      have gilo := inverse_square_lower ip ui
      have hfee := small_fee ip tp bp late₁.le
      have d : δ ≤ 2*u-a := (min_le_left _ _).trans (min_le_right _ _)
      have hδ := div_le_div_of_nonneg_right d (by positivity : 0 ≤ (i:ℝ)^2)
      unfold weight
      dsimp only [a] at hδ
      linarith [δi,min_le_left (g i) (2*g j),(late tp ti).2,
        sub_div (2*u) (1/(2*b^2)) ((i:ℝ)^2),mul_div_assoc 2 u ((i:ℝ)^2)]
  · change S*i ≤ j at far
    have ju : u*((j:ℝ)+S) ≤ j := by nlinarith
    rcases early with ti|tlt
    · have gil := far_weight ip jp Sp far ju
      have d : δ ≤ u*S^2-2 := (min_le_right _ _).trans (min_le_left _ _)
      have hδ := div_le_div_of_nonneg_right d (by positivity : 0 ≤ (j:ℝ)^2)
      unfold weight
      linarith [min_le_right (g i) (2*g j),(late tp ti).1,
        sub_div (u*S^2) 2 ((j:ℝ)^2),mul_div_assoc 2 (1:ℝ) ((j:ℝ)^2)]
    · by_cases ti : t ≤ i
      · have gil := far_weight ip jp Sp far ju
        have d : δ ≤ u*S^2-2 := (min_le_right _ _).trans (min_le_left _ _)
        have hδ := div_le_div_of_nonneg_right d (by positivity : 0 ≤ (j:ℝ)^2)
        unfold weight
        linarith [min_le_right (g i) (2*g j),(late tp ti).1,
          sub_div (u*S^2) 2 ((j:ℝ)^2),mul_div_assoc 2 (1:ℝ) ((j:ℝ)^2)]
      · have ht := large_fee jp tp tlt.le
        have d : δ ≤ A-2 := (min_le_right _ _).trans (min_le_right _ _)
        have hδ := div_le_div_of_nonneg_right d (by positivity : 0 ≤ (j:ℝ)^2)
        unfold weight
        rw [show price t i=fee t from if_pos (lt_of_not_ge ti)]
        dsimp only [A,B] at hδ ht
        linarith [min_le_right (g i) (2*g j),
          sub_div (1/(2*((1:ℝ)/2-ε)^2)) 2 ((j:ℝ)^2),mul_div_assoc 2 (1:ℝ) ((j:ℝ)^2)]

end Numeric


def bad (C : ℕ×ℕ→J) (ε : ℝ) (x : ℕ×ℕ) : Prop :=
  violates ε (min x.1 x.2) (max x.1 x.2) (birth C (C x))

noncomputable instance (C : ℕ×ℕ→J) (ε : ℝ) : DecidablePred (bad C ε) :=
  Classical.decPred _

theorem birth_stability {C : ℕ×ℕ→J} (prop : separate C) {c : ℝ} (hc : 0 ≤ c)
    (cap : ∀ n,((symbols C n).card:ℝ) ≤ Real.sqrt 2*n+c)
    {ε : ℝ} (ep : 0 < ε) (el : ε < 1/10) (η : ℝ) (hp : 0 < η) :
    ∃ R,∀ N≥R,(((square N).filter (bad C ε)).card:ℝ) ≤ η*(N:ℝ)^2 := by
  obtain ⟨δ,dp,m,est⟩ := weighted_failure ep el
  apply exceptions (bounded_prefix_slack prop hc cap) (bad C ε) dp (m:=m) _ η hp
  intro x xp yp un hh bb
  let i := min x.1 x.2
  let j := max x.1 x.2
  have sq : x∈square j := square_mem.mpr
    ⟨mem_Ico.mpr ⟨xp,by dsimp [j]; omega⟩,mem_Ico.mpr ⟨yp,by dsimp [j]; omega⟩,un⟩
  have ap : C x∈symbols C j := mem_image_of_mem C sq
  have jp : birth C (C x) ≤ j := (appears_iff ap j).mp ap
  have bpos := birth_pos ap
  rcases lt_or_gt_of_ne un with a|a
  · have h := est _ _ _ xp a
      (show m < x.2 by simpa only [max_eq_right a.le] using hh) bpos
      (show birth C (C x) ≤ x.2 by simpa only [j,max_eq_right a.le] using jp)
      (by simpa only [bad,min_eq_left a.le,max_eq_right a.le] using bb)
    simpa only [slack,priced,value,tri,if_pos a,if_neg (not_lt.mpr a.le),add_zero,max_eq_right a.le] using h
  · have h := est _ _ _ yp a
      (show m < x.1 by simpa only [max_eq_left a.le] using hh) bpos
      (show birth C (C x) ≤ x.1 by simpa only [j,max_eq_left a.le] using jp)
      (by simpa only [bad,min_eq_right a.le,max_eq_left a.le] using bb)
    simpa only [slack,priced,value,tri,if_pos a,if_neg (not_lt.mpr a.le),zero_add,max_eq_left a.le,
      add_comm (price (birth C (C x)) x.2)] using h

end PrefixColours.PriceSlack
