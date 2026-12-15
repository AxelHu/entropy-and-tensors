import SteinerMatching.Normalized

/-! The dimension-dependent Steiner-star versus perfect-matching bound. -/
noncomputable section
open Finset Module
open scoped RealInnerProductSpace
namespace SteinerMatching
variable {ι E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
set_option maxHeartbeats 1400000

variable [Fintype ι] [FiniteDimensional ℝ E]
local notation "d" => (finrank ℝ E : ℝ)
open Dual

lemma one_factor {a : ℝ} (ha : 1 ≤ a) : 1 ≤ factor a := by
  rw [factor,Real.one_le_sqrt,le_div_iff₀ (by linarith)]
  linarith

lemma from_positive [DecidableEq ι] (x : ι → E) (hd : 3 ≤ finrank ℝ E)
    (he : Even (Fintype.card ι)) (hk : 2 < Fintype.card ι) {p : Point ι}
    (a : Opt (fun i j => dist (x i) (x j)) p) (hr : ∀ i, 0 < p.1 i) :
    ∃ y : E, (∑ i, dist (x i) y) ≤ factor d*expense p := by
  haveI : Nonempty ι := Fintype.card_pos_iff.mp (by omega)
  haveI : Nontrivial E := Module.finrank_pos_iff.mp (by omega : 0<finrank ℝ E)
  have hp : 0 < ∑ i, p.1 i := sum_pos (fun i _ => hr i) univ_nonempty
  let t := (∑ i,p.1 i)⁻¹
  have ht : 0 < t := inv_pos.mpr hp
  have hR : t*(∑ i, p.1 i)=1 := inv_mul_cancel₀ hp.ne'
  have sym := fun i j => dist_comm (x i) (x j)
  obtain ⟨b,hb,hz,hx⟩ := a.normal he hr sym (fun i j l => dist_triangle _ _ _)
    (fun i => dist_self _) hk ht hR
  have hz' (s) (h : 0 < b.z s) : 0 < p.2 s :=
    (mul_pos_iff_of_pos_left ht).mp ((hz s) ▸ h)
  have hc : ∀ s, 0 < b.z s → Odd s.card ∧ s.card ≤ sᶜ.card :=
    fun _ h => ⟨a.priced (hz' _ h),a.orientation he (hz' _ h)⟩
  have ht' : ∀ s, 0 < b.z s → s.card=3 → b.Tight s := by
    intro s h h3 i hi j hj hn
    rw [hx,hb,hb,a.triple sym (hz' _ h) h3 hi hj hn,mul_add]
  obtain ⟨y,hy⟩ := b.euclidean (fun i => t • x i) hd he
    (by intros;simp [hx,dist_smul₀,Real.norm_eq_abs,abs_of_pos ht]) hc ht'
  refine ⟨t⁻¹ • y,?_⟩
  apply le_of_mul_le_mul_left _ ht
  have hi (i) : t*dist (x i) (t⁻¹ • y) = dist (t • x i) y := by
    have h := dist_smul₀ t (x i) (t⁻¹ • y)
    rw [smul_inv_smul₀ ht.ne',Real.norm_eq_abs,abs_of_pos ht] at h
    exact h.symm
  have hu : t*expense p = 1-b.Z := by
    rw [expense_val,mul_sub,hR,Table.Z]
    simp only [hz,← mul_sum]
  rw [mul_sum,mul_left_comm t (factor d),hu];simp_rw [hi];exact hy

omit [FiniteDimensional ℝ E] [InnerProductSpace ℝ E] in
lemma pair_case (x : ι → E) (hk : Fintype.card ι=2) (σ : Partner ι) :
    ∃ y : E, 2*(∑ i, dist (x i) y) = ∑ i, dist (x i) (x (σ.mate i)) := by
  classical
  haveI : Nonempty ι := Fintype.card_pos_iff.mp (by omega)
  let v := Classical.arbitrary ι
  have hv : ({v,σ.mate v} : Finset ι)=univ := eq_of_subset_of_card_le (subset_univ _) (by
    simp [hk,σ.ne v])
  refine ⟨x v,?_⟩
  rw [← hv]
  simp [σ.ne v,σ.invol v,dist_comm (x v) (x (σ.mate v)),two_mul]

theorem steiner_matching (x : ι → E) (hd : 3 ≤ finrank ℝ E) (he : Even (Fintype.card ι)) :
    ∃ (y : E) (σ : Partner ι), 2*(∑ i, dist (x i) y) ≤
      factor d*∑ i, dist (x i) (x (σ.mate i)) := by
  classical
  by_cases h0 : Fintype.card ι=0
  · haveI : IsEmpty ι := Fintype.card_eq_zero_iff.mp h0
    exact ⟨0,⟨id,fun _ => rfl,fun i => isEmptyElim i⟩,by simp⟩
  have hk : 2 ≤ Fintype.card ι := by rw [Nat.even_iff] at he;omega
  obtain ⟨p,a,σ,hσ⟩ := certificate (fun i j => dist (x i) (x j))
    (fun i j => dist_comm _ _) he hk
  have hf : 1 ≤ factor d := one_factor (by exact_mod_cast show 1 ≤ finrank ℝ E by omega)
  have hc : 0 ≤ ∑ i, dist (x i) (x (σ.mate i)) := sum_nonneg fun _ _ => dist_nonneg
  rcases hk.eq_or_lt with hk|hk
  · obtain ⟨y,hy⟩ := pair_case x hk.symm σ
    exact ⟨y,σ,hy.le.trans (le_mul_of_one_le_left hc hf)⟩
  by_cases hr : ∀ i, 0 < p.1 i
  · obtain ⟨y,hy⟩ := from_positive x hd he hk a hr
    refine ⟨y,σ,?_⟩
    linarith only [hy,mul_le_mul_of_nonneg_left hσ (zero_le_one.trans hf)]
  push Not at hr
  obtain ⟨v,hv⟩ := hr
  have hz := le_antisymm hv (a.nonnegative (fun i j l => dist_triangle _ _ _) hk v)
  refine ⟨x v,σ,?_⟩
  linarith only [a.at_zero he (fun i => dist_self _) hz,hσ,le_mul_of_one_le_left hc hf]

end SteinerMatching
