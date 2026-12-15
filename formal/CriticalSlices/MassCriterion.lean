import FixedSlices.FullSlices
import CriticalSlices.OuterNull

/-! Outer probability bound for arbitrary prefix-dependent projections. -/
noncomputable section
namespace FixedSlices
open Metric MeasureTheory Filter Topology Finset
open scoped Classical
variable {E : Type*} [MetricSpace E] {d b : ℝ}
    (α : ℕ → Type*) [∀ i, Fintype (α i)] [∀ i, Nonempty (α i)]
    [∀ i, MeasurableSpace (α i)] [∀ i, MeasurableSingletonClass (α i)]
    (τ : Pace) (hs : ∀ i, Real.exp ((d-τ.loss i)*τ.step i) ≤ Fintype.card (α i))
    (F : (∀ i, α i) → E)
    (hb : ∀ (i : ℕ) (U : Set (∀ i, α i)) (x : ∀ i, α i), x ∈ U →
      (∀ y ∈ U, ∀ w ∈ U, ∀ j < i, y j = w j) →
      (∀ y ∈ U, ∀ w ∈ U, dist (F y) (F w) ≤ τ.r (i+1)) →
      ((univ.filter fun a : α i => ∃ y ∈ U, y i = a).card:ℝ) ≤ Real.exp (b*τ.step i))
include hs hb

lemma branch_mass
    {n : ℕ} (T : Set (∀ i, α i))
    (ht : ∀ x ∈ T, ∀ y ∈ T, dist (F x) (F y) ≤ τ.r n) :
    (stream α).real T ≤ Real.exp (-((d-b)*τ.T n-τ.err n)) := by
  let G (i : ℕ) := Real.exp (b*(τ.T n-τ.T i)-(d*τ.T n-τ.err n))
  have aux (i : ℕ) (h : i ≤ n) :
      ∀ U ⊆ T, (∀ x ∈ U, ∀ y ∈ U, ∀ j < i, x j = y j) → (stream α).real U ≤ G i := by
    induction h using Nat.decreasingInduction with
    | self =>
      intro U _ hu
      rcases U.eq_empty_or_nonempty with rfl|⟨x,hx⟩
      · rw [measureReal_empty];exact (Real.exp_pos _).le
      refine (measureReal_mono (show U ⊆ Cyl α x n from fun y hy => hu y hy x hx)).trans ?_
      simpa only [G,sub_self,mul_zero,zero_sub] using cyl_small α τ hs x n
    | of_succ i hi ih =>
      intro U hU hp
      rcases U.eq_empty_or_nonempty with rfl|⟨x,hx⟩
      · rw [measureReal_empty];exact (Real.exp_pos _).le
      let S := univ.filter fun a : α i => ∃ y ∈ U, y i = a
      let f := fun a : α i => {y ∈ U | y i = a}
      have cover : U ⊆ ⋃ a ∈ S, f a := by
        intro y hy
        exact Set.mem_iUnion.mpr ⟨y i,Set.mem_iUnion.mpr
          ⟨mem_filter.mpr ⟨mem_univ _,y,hy,rfl⟩,hy,rfl⟩⟩
      have bound (a) : (stream α).real (f a) ≤ G (i+1) := by
        apply ih _ (fun _ hy => hU hy.1)
        intro y hy z hz j hj
        rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hj) with hj | rfl
        · exact hp y hy.1 z hz.1 _ hj
        exact hy.2.trans hz.2.symm
      have card : (S.card:ℝ) ≤ Real.exp (b*τ.step i) := by
        exact hb _ _ _ hx hp (fun y hy z hz =>
          (ht y (hU hy) z (hU hz)).trans (τ.r_anti.antitone hi))
      refine (measureReal_mono (μ:=stream α) cover (measure_ne_top _ _)).trans ((measureReal_biUnion_finset_le S f).trans
        ((sum_le_sum (fun a _ => bound a)).trans ?_))
      rw [sum_const,nsmul_eq_mul]
      apply (mul_le_mul_of_nonneg_right card (Real.exp_pos _).le).trans
      unfold G
      rw [←Real.exp_add,τ.T_succ]
      apply le_of_eq
      congr 1
      ring
  have h := aux 0 (Nat.zero_le _) T Set.Subset.rfl (fun _ _ _ _ _ hj => by omega)
  refine h.trans_eq ?_
  unfold G
  rw [τ.T_zero]
  congr 1
  ring


lemma projection_thin
    (a : ℝ) (ha : 0 < a) (hd : a < d-b) :
    Thin (stream α) F a := by
  obtain ⟨N,hN⟩ := eventually_atTop.mp (τ.overhead ha hd 0)
  filter_upwards [Ioo_mem_nhdsGT (τ.r_pos N)] with r hr T ht
  have he : ∃ n, τ.r (n+1) < r := by
    obtain ⟨n,hn⟩ := (τ.decay.eventually_lt_const hr.1).exists
    exact ⟨n,(τ.r_anti (Nat.lt_succ_self n)).trans hn⟩
  let n := Nat.find he
  have hn : τ.r (n+1) < r := Nat.find_spec he
  have hle : N ≤ n := by
    by_contra! hh
    exact hr.2.not_ge ((τ.r_anti.antitone hh).trans hn.le)
  have hl : r ≤ τ.r n := by
    cases hn' : n with
    | zero => exact hr.2.le.trans (τ.r_anti.antitone (Nat.zero_le _))
    | succ m =>
      have hm : m < Nat.find he := by change m < n;omega
      exact le_of_not_gt (Nat.find_min he hm)
  refine (branch_mass α τ hs F hb (n:=n) T
    (fun x hx y hy => (ht x hx y hy).trans hl)).trans ?_
  refine le_trans ?_ (Real.rpow_le_rpow (τ.r_pos _).le hn.le ha.le)
  rw [Real.rpow_def_of_pos (τ.r_pos _),Pace.r,Real.log_exp,Real.exp_le_exp]
  linarith only [hN n hle]


end FixedSlices
