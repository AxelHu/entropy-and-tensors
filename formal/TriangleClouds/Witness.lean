import TriangleClouds.Limit
import TriangleClouds.Gap
import TriangleClouds.Free

noncomputable section
namespace TriangleClouds
open Finset Metric Filter Topology
open scoped Classical NNReal ENNReal

def fixed (f : Letter → Space → Space) (K : Set Space) : Prop :=
  K.Nonempty ∧ IsCompact K ∧ K = ⋃ i, f i '' K

theorem cubic_root : ∃! p : ℝ, 7 / 4 < p ∧ p < 9 / 5 ∧ p ^ 3 - 2*p - 2 = 0 := by
  obtain ⟨p,hp⟩ := has_root
  refine ⟨p,⟨hp.lo,hp.hi,hp.cubic⟩,?_⟩
  rintro q ⟨hq,_,he⟩
  have e : (q-p)*(q^2+p*q+p^2-2) = 0 := by linear_combination he - hp.cubic
  have hpq : 0 < p*q := mul_pos hp.pos (by linarith)
  exact sub_eq_zero.mp ((mul_eq_zero.mp e).resolve_right
    (show 0 < q^2+p*q+p^2-2 by nlinarith [hp.square]).ne')

theorem triangle_clouds (p : ℝ) (hp : Root p) :
    let t := p⁻¹
    1/2 < t ∧ t < 2/3 ∧
    (∀ i, Function.Bijective (F t i)) ∧
    (∀ i x y, dist (F t i x) (F t i y) = t * dist x y) ∧
    Function.Injective (fun w : List Letter => fun x => w.foldr (F t) x) ∧
    ∃ K : Set Space,
      (fixed (F t) K ∧ ∀ L, fixed (F t) L → L = K) ∧ 0 ∈ K ∧ north ∈ K ∧
      (∀ r : ℝ, 0 < r → 0 < externalCoveringNumber r.toNNReal K ∧
        externalCoveringNumber r.toNNReal K ≠ ⊤) ∧
      (∀ x R (r : ℝ), 0 < r → externalCoveringNumber r.toNNReal (K ∩ closedBall x R) ≠ ⊤) ∧
      Tendsto (profile K) (𝓝[>] 0) (𝓝 (upperBox K)) ∧
      Tendsto (localRate K) (𝓝[>] 0) (𝓝 (quasiAssouad K)) ∧
      upperBox K ≤ Real.log 3 / -Real.log t ∧
      Real.log 3 / -Real.log t < 2 ∧
      quasiAssouad K = 2 ∧ upperBox K < quasiAssouad K ∧
      (∃ δ : ℝ, 0 < δ ∧ localRate K δ = 2) ∧
      ∀ y : ℝ, 0 ≤ y → y ≤ 1 → y • north ∈ K := by
  dsimp only
  obtain ⟨K,hf,hb,hz,hv⟩ := attractor hp.invpos hp.small
  have hl := box_bound hp.invpos hp.lt hf hb
  have hq := full hp hf hz
  refine ⟨hp.large,hp.small,sim_bijective hp.invpos,sim hp.invpos,free hp,K,
    ⟨⟨hf.nonempty,hf.compact,hf.inv⟩,fun _ hk => sim_unique hp.invpos hp.small
      ⟨hk.1,hk.2.1,hk.2.2⟩ hf⟩,hz,hv,fun r hr => ⟨externalCoveringNumber_pos_iff.mpr hf.nonempty,
      finite_cover hp.invpos hp.lt hf hb hr⟩,?_,box_limit hp.invpos hp.lt hf hb,tendsto_local K,
    hl,strict_bound hp,hq,lt_of_le_of_lt hl ((strict_bound hp).trans_eq hq.symm),
    ⟨gap p,hp.gap_pos,full_rate hp hf hz⟩,
    fun _ u v => vertical hp.invpos hp.large.le hp.lt hf hz ⟨u,v⟩⟩
  exact fun x R r hr => ne_top_of_le_ne_top (ENat.coe_ne_top _) (grid x K hr)

end TriangleClouds
