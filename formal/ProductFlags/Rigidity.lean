import ProductFlags.Results
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Tactic

/-! Rigidity at the dyadic reciprocal-cost optimum. A nonempty
plateau pays its logarithmic length at the optimal rate only at the
doubling ratio, and only at the minimum allowed product size. -/

noncomputable section
open Finset Real
open scoped Pointwise

namespace ProductFlags.Rigidity

private theorem log_two_half : (1:ℝ)/2<log 2 := by
  have e := log_lt_sub_one_of_pos (show 0<(1:ℝ)/2 by norm_num) (by norm_num)
  rw [log_div (by norm_num) (by norm_num),log_one,zero_sub] at e
  linarith

/-- The scalar run bound is sharp only for t=2 and capacity D=2. -/
theorem sharp_run_scalar {t D : ℝ} (t1 : 1<t) (D2 : 2≤D) (Dt : t≤D) :
    log t/log 2≤D*(1-1/t) ∧
    (log t/log 2=D*(1-1/t) ↔ t=2 ∧ D=2) := by
  have p : 0<t := by linarith
  have gap : 0<1-1/t := by
    have x := (div_lt_iff₀ p).mpr (show (1:ℝ)<1*t by simpa using t1)
    linarith
  have l2 : 0<log 2 := by linarith [log_two_half]
  by_cases h : t=2
  · subst t
    rw [div_self l2.ne']
    constructor
    · linarith
    · constructor
      · intro h; exact ⟨rfl,by linarith⟩
      · rintro ⟨_,rfl⟩; norm_num
  have less : log t/log 2<D*(1-1/t) := by
    rcases lt_or_gt_of_ne h with t2|t2
    · let a := 2-2/t
      let b := 2/t-1
      have ap : 0<a := by
        dsimp [a]
        have e := (div_lt_iff₀ p).mpr (show (2:ℝ)<2*t by linarith)
        linarith
      have bp : 0<b := by
        dsimp [b]
        have e := (lt_div_iff₀ p).mpr (show (1:ℝ)*t<2 by simpa using t2)
        linarith
      have ab : a+b=1 := by dsimp [a,b]; ring
      have e := strictConcaveOn_log_Ioi.2 (show (1:ℝ)/2 ∈ Set.Ioi 0 by norm_num)
        (show (1:ℝ) ∈ Set.Ioi 0 by norm_num) (by norm_num) ap bp ab
      have eq : a • ((1:ℝ)/2)+b • (1:ℝ)=1/t := by
        simp only [smul_eq_mul,mul_one]; dsimp [a,b]; ring
      rw [eq,log_div (by norm_num) p.ne',log_div (by norm_num) (by norm_num),
        log_one,zero_sub,smul_zero,add_zero,smul_eq_mul] at e
      have hh : log t / log 2<a := (div_lt_iff₀ l2).mpr (by linarith)
      have aa : a=2*(1-1/t) := by dsimp [a]; ring
      exact hh.trans_le (aa ▸ mul_le_mul_of_nonneg_right D2 gap.le)
    · have tp : 0<t/2 := by positivity
      have n2 : t/2≠1 := by linarith
      have e := log_lt_sub_one_of_pos tp n2
      rw [log_div p.ne' (by norm_num)] at e
      have z := mul_pos (show 0<t-2 by linarith) (show 0<log 2-1/2 by linarith [log_two_half])
      have hh : log t/log 2<t-1 := (div_lt_iff₀ l2).mpr (by nlinarith)
      have eq : t-1=t*(1-1/t) := by rw [mul_sub,mul_one,mul_one_div_cancel p.ne']
      exact hh.trans_le (eq ▸ mul_le_mul_of_nonneg_right Dt gap.le)
  exact ⟨less.le,fun e => (less.ne e).elim,fun e => (h e.1).elim⟩

/-- Plateau cost D(1/a−1/b) equals its logarithmic length divided
by log 2 exactly when b=2a and D=2a. -/
theorem plateau_exact {a b D : ℝ} (ap : 0<a) (ab : a<b) (hD : 2*a≤D) (bD : b≤D) :
    (log b-log a)/log 2≤D*(1/a-1/b) ∧
      ((log b-log a)/log 2=D*(1/a-1/b) ↔ b=2*a ∧ D=2*a) := by
  have bp := ap.trans ab
  have t1 : 1<b/a := (lt_div_iff₀ ap).mpr (by simpa using ab)
  have D2 : 2≤D/a := (le_div_iff₀ ap).mpr hD
  have Dt : b/a≤D/a := div_le_div_of_nonneg_right bD ap.le
  have h := sharp_run_scalar t1 D2 Dt
  have eq : D/a*(1-1/(b/a))=D*(1/a-1/b) := by field_simp
  rw [log_div bp.ne' ap.ne',eq] at h
  refine ⟨h.1,h.2.trans ?_⟩
  constructor
  · rintro ⟨u,v⟩
    exact ⟨(div_eq_iff ap.ne').mp u,(div_eq_iff ap.ne').mp v⟩
  · rintro ⟨u,v⟩
    exact ⟨(div_eq_iff ap.ne').mpr u,(div_eq_iff ap.ne').mpr v⟩


theorem last_maximal_plateau {d : ℕ→ℕ} (h : Schedule d) {N : ℕ} (hn : 1<N) :
    ∃ a D, 1≤a ∧ a<N ∧ 2*a≤D ∧ N≤D ∧ (∀ i∈Ico a N,d i=D) ∧ (a=1 ∨ d (a-1)≠D) := by
  classical
  let D := d (N-1)
  let P := fun a : ℕ => 1≤a ∧ ∀ i∈Ico a N,d i=D
  have pre : P (N-1) := by
    refine ⟨by omega,fun i hi => ?_⟩
    obtain ⟨hi₁,hi₂⟩ := mem_Ico.mp hi
    rw [show i=N-1 by omega]
  have hp : ∃ a,P a := ⟨N-1,pre⟩
  let a := Nat.find hp
  obtain ⟨ha,eq⟩ := Nat.find_spec hp
  have han : a<N := (Nat.find_min' hp pre).trans_lt (by omega)
  have hb : N≤D := (show N=(N-1)+1 by omega) ▸ h.space (N-1)
  have key (ne : a≠1) : d (a-1)≠D := by
    intro hm
    have prev : P (a-1) := by
      refine ⟨by omega,?_⟩
      intro i hi
      obtain ⟨hi,hj⟩ := mem_Ico.mp hi
      by_cases ei : i=a-1
      · exact ei.symm ▸ hm
      · exact eq i (mem_Ico.mpr ⟨by omega,hj⟩)
    exact (show a-1<a by omega).not_ge (Nat.find_min' hp prev)
  have hd : 2*a≤D := by
    by_cases e : a=1
    · omega
    have ed := eq a (mem_Ico.mpr ⟨le_rfl,han⟩)
    have ep : a-1+1=a := by omega
    have ej := h.jump (a-1) (by rw [ep,ed]; exact key e)
    rwa [ep,ed] at ej
  exact ⟨a,D,ha,han,hd,hb,eq,em _ |>.imp id key⟩

private theorem last_plateau {d : ℕ→ℕ} (h : Schedule d) {N : ℕ} (hn : 1<N) :
    ∃ a D, 1≤a ∧ a<N ∧ 2*a≤D ∧ N≤D ∧ ∀ i∈Ico a N,d i=D := by
  obtain ⟨a,D,ha,han,hd,hb,eq,_⟩ := last_maximal_plateau h hn
  exact ⟨a,D,ha,han,hd,hb,eq⟩

theorem integrated_plateau {d : ℕ→ℕ} {a b D : ℕ}
    (ap : 1≤a) (ab : a≤b) (h : ∀ j∈Ico a b,d j=D) :
    integrated d b=integrated d a + D*(1/(a:ℝ)-1/(b:ℝ)) := by
  unfold integrated
  rw [←sum_Ico_consecutive _ ap ab]
  congr 1
  have eq : ∑ j ∈ Ico a b, (d j:ℝ)/(j*((j:ℝ)+1)) =
      ∑ j ∈ Ico a b, (-(D:ℝ)/((j:ℝ)+1) - (-(D:ℝ)/j)) := by
    apply sum_congr rfl
    intro j hj
    rw [h j hj]
    have jp : 0<(j:ℝ) := by exact_mod_cast (show 0<j from ap.trans (mem_Ico.mp hj).1)
    field_simp
    ring
  rw [eq]
  have e := sum_Ico_sub (fun j : ℕ => -(D:ℝ)/j) ab
  simp only [Nat.cast_succ] at e
  rw [e]
  ring

/-- Equality at a dyadic cutoff forces the actual block profile. In
fact, equality with log N/log 2 itself also forces N to be dyadic. -/
theorem schedule_rigidity {d : ℕ→ℕ} (h : Schedule d) {N : ℕ} (hn : 1≤N) :
    log (N:ℝ)/log 2≤ integrated d N ∧
      (integrated d N=log (N:ℝ)/log 2 →
        ∃ k : ℕ, N=2^k ∧ ∀ j∈Ico 1 N,d j=block j) := by
  induction N using Nat.strong_induction_on with
  | h N ih =>
    by_cases e : N=1
    · subst N
      constructor
      · simp [integrated]
      · intro _; exact ⟨0,by norm_num,by simp⟩
    have hn2 : 1<N := lt_of_le_of_ne hn fun h => e h.symm
    obtain ⟨a,D,ap,ab,hD,bD,eq⟩ := last_plateau h hn2
    obtain ⟨L,R⟩ := ih a ab ap
    have a0 : (0:ℝ)<a := by exact_mod_cast ap
    have ab' : (a:ℝ)<N := by exact_mod_cast ab
    have hD' : 2*(a:ℝ)≤D := by exact_mod_cast hD
    have bD' : (N:ℝ)≤D := by exact_mod_cast bD
    obtain ⟨u,v⟩ := plateau_exact a0 ab' hD' bD'
    have s := integrated_plateau ap ab.le eq
    refine ⟨by linarith [sub_div (log (N:ℝ)) (log (a:ℝ)) (log 2)],?_⟩
    intro H
    have haEq : integrated d a=log (a:ℝ)/log 2 := by
      linarith [sub_div (log (N:ℝ)) (log (a:ℝ)) (log 2)]
    have hEq : (log (N:ℝ)-log (a:ℝ))/log 2=(D:ℝ)*(1/(a:ℝ)-1/(N:ℝ)) := by
      linarith [sub_div (log (N:ℝ)) (log (a:ℝ)) (log 2)]
    obtain ⟨nb,dd⟩ := v.mp hEq
    have nb' : N=2*a := by exact_mod_cast nb
    have dd' : D=2*a := by exact_mod_cast dd
    obtain ⟨k,ak,hak⟩ := R haEq
    have nk : N=2^(k+1) := by rw [nb',ak,pow_succ,Nat.mul_comm]
    refine ⟨k+1,nk,fun j hj => ?_⟩
    by_cases ja : j<a
    · exact hak j (mem_Ico.mpr ⟨(mem_Ico.mp hj).1,ja⟩)
    · have ltN := (mem_Ico.mp hj).2
      have hai : 2^k≤j := by rw [←ak]; omega
      have haj : j<2^(k+1) := by rwa [←nk]
      have e := Nat.log_eq_of_pow_le_of_lt_pow hai haj
      rw [eq j (mem_Ico.mpr ⟨le_of_not_gt ja,ltN⟩),block,e]
      exact dd'.trans (nb'.symm.trans nk)

theorem dyadic_equality {d : ℕ→ℕ} (h : Schedule d) (k : ℕ)
    (he : integrated d (2^k)=minimal (2^k)) :
    ∀ j∈Ico 1 (2^k),d j=block j := by
  have np : 1≤2^k := by exact Nat.succ_le_of_lt (by positivity)
  have hEq : integrated d (2^k) = log ((2^k:ℕ):ℝ)/log 2 := by
    rw [he,minimal,Nat.log_pow (by norm_num)]
    push_cast
    rw [Real.log_pow]
    have l2 : log 2≠0 := (log_pos (by norm_num)).ne'
    have p : (2:ℝ)^k ≠ 0 := by positivity
    field_simp [l2,p]
    rw [pow_succ]
    ring
  obtain ⟨_,_,hh⟩ := (schedule_rigidity h np).2 hEq
  exact hh


/-- The elementary group-theoretic last step of the chain
classification, after translating both factors to contain the unit. -/
theorem normalized_product_subgroup {G : Type*} [Group G] [DecidableEq G]
    (A B : Finset G) (a1 : 1∈A) (b1 : 1∈B) (ab : A.card=B.card)
    (h : (A*B).card=A.card) :
    ∃ H : Subgroup G, (A : Set G)=(H:Set G) ∧ (B:Set G)=(H:Set G) := by
  have ain : A⊆A*B := fun x hx => mem_mul.mpr ⟨x,hx,1,b1,mul_one x⟩
  have bin : B⊆A*B := fun x hx => mem_mul.mpr ⟨1,a1,x,hx,one_mul x⟩
  have ea : A=A*B := eq_of_subset_of_card_le ain h.le
  have eb : B=A*B := eq_of_subset_of_card_le bin (h.trans ab).le
  have eq : A=B := ea.trans eb.symm
  have e : A*A=A := (congrArg (fun C => A*C) eq).trans ea.symm
  have prod {x y : G} (hx : x∈A) (hy : y∈A) : x*y∈A :=
    e ▸ mem_mul.mpr ⟨x,hx,y,hy,rfl⟩
  have inv {x : G} (hx : x∈A) : x⁻¹∈A := by
    let J := A.image (fun y => x*y)
    have jsub : J⊆A := by
      intro z hz
      obtain ⟨y,hy,rfl⟩ := mem_image.mp hz
      exact prod hx hy
    have card : J.card=A.card := card_image_of_injective _ (fun a b h => mul_left_cancel h)
    have je : J=A := eq_of_subset_of_card_le jsub card.ge
    have oneJ : 1∈J := je.symm ▸ a1
    obtain ⟨y,hy,hey⟩ := mem_image.mp oneJ
    have yy : y=x⁻¹ := by
      calc
        y = x⁻¹*(x*y) := by simp
        _ = x⁻¹ := by rw [hey,mul_one]
    exact yy ▸ hy
  let H : Subgroup G :=
    { carrier := (A : Set G)
      one_mem' := a1
      mul_mem' := fun hx hy => prod hx hy
      inv_mem' := fun hx => inv hx }
  exact ⟨H,rfl,congrArg (fun C : Finset G => (C:Set G)) eq.symm⟩

end ProductFlags.Rigidity
