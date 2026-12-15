import SteinerMatching.Regular
import SteinerMatching.Rigidity

/-! Unscale the equality classification. -/
noncomputable section
open Finset Module
open scoped RealInnerProductSpace
namespace SteinerMatching
variable {ι E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [Fintype ι]
set_option maxHeartbeats 1600000
local notation "k" => (Fintype.card ι : ℝ)
local notation "d" => (finrank ℝ E : ℝ)

variable [FiniteDimensional ℝ E]
open Dual

lemma recognized [DecidableEq ι] [Nonempty ι] (b : Table ι) (u : ι → E)
    (hd : 1<d) (hx : ∀ i j, b.x i j=dist (u i) (u j))
    (hs : ∑ i, (b.r i)⁻¹ • u i=0) (hf : factor d ≤ ∑ i,‖u i‖) :
    Regular u := by
  obtain ⟨hn,he⟩ := b.equal u hx hs hd hf
  let v := Classical.arbitrary ι
  have h₁ (i) := (he i v).1
  have hp := b.pos v
  have hu (i j) (h : u i ≠ u j) : dist (u i) (u j)=2*b.r v := by
    rw [← hx,← h₁ i]
    exact (he i j).2.resolve_left (by rw [hx];exact dist_ne_zero.mpr h)
  have hz : ∑ i,u i=0 := by
    simp_rw [h₁] at hs
    rw [← smul_sum] at hs
    exact (smul_eq_zero.mp hs).resolve_left (inv_pos.mpr hp).ne'
  refine ⟨b.r v,hp,hu,?_⟩
  intro i
  exact_mod_cast balanced u (by linarith : 0 ≤ d) hp hu hz (by intro j;rw [hn,h₁]) i

lemma rigid_positive [DecidableEq ι] (x : ι → E) (hd : 3 ≤ finrank ℝ E)
    (he : Even (Fintype.card ι)) (hk : 2 < Fintype.card ι) {p : Point ι}
    (a : Opt (fun i j => dist (x i) (x j)) p) (hr : ∀ i, 0 < p.1 i)
    (hf : ∀ y : E, factor d*expense p ≤ ∑ i, dist (x i) y) : Regular x := by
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
  have hu : t*expense p = 1-b.Z := by
    rw [expense_val,mul_sub,hR,Table.Z]
    simp only [hz,← mul_sum]
  let U := fun i => t • x i
  have hd' : 1 < d := by exact_mod_cast show 1 < finrank ℝ E by omega
  have hx' : ∀ i j, b.x i j=dist (U i) (U j) := by
    intros;simp [hx,U,dist_smul₀,Real.norm_eq_abs,abs_of_pos ht]
  have hv (y : E) : factor d*(1-b.Z) ≤ ∑ i, dist (U i) y := by
    have hi (i) : t*dist (x i) (t⁻¹ • y) = dist (t • x i) y := by
      have h := dist_smul₀ t (x i) (t⁻¹ • y)
      rw [smul_inv_smul₀ ht.ne',Real.norm_eq_abs,abs_of_pos ht] at h
      exact h.symm
    have h := mul_le_mul_of_nonneg_left (hf (t⁻¹ • y)) ht.le
    rw [mul_sum,mul_left_comm t (factor d),hu] at h
    simp_rw [hi] at h
    exact h
  have hZ := b.no_blossoms U hd he hx' hc ht' hv
  obtain ⟨q,hq⟩ := b.recenter U (by exact_mod_cast Fintype.card_pos)
  apply (shift_regular ht q x).mp
  apply recognized b _ hd' _ hq
  · simpa only [U,hZ,sub_zero,mul_one,dist_eq_norm] using hv q
  intro i j
  rw [hx',dist_sub_right]

end SteinerMatching
