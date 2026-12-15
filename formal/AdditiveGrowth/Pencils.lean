import AdditiveGrowth.Detection
import AdditiveGrowth.Cover
import Mathlib.Tactic.Abel

/-! One out of finitely many integer slopes rejects a nearby cluster. -/

noncomputable section
namespace AdditiveGrowth
open Finset
open scoped Classical Pointwise

variable {E : Type*} [NormedAddCommGroup E]

def rejects (B : Finset E) (m : ℕ) (ε ρ : ℝ) : Prop :=
  ∀ b ∈ B, ∀ v : E, v ≠ 0 → ρ ≤ ‖v‖ →
    ∃ j ≤ m, ∀ b' ∈ B, ε * ‖v‖ < dist (b + j • v) b'

def sensor (j : ℕ) (p : E × E) := p.2 + j • p.1

variable [NormedSpace ℝ E] {A B : Finset E} {m : ℕ} {ε ρ : ℝ}

lemma off_cluster (hB : rejects B m ε ρ) (hε : 0 < ε)
    {C : Finset E} {z x : E} {r : ℝ} (hr : 0 < r) (hp : ρ ≤ r)
    (hd : ∀ c ∈ C, dist c z < ε / ((m:ℝ)+1) * r) (hx : r ≤ dist x z)
    (b : E) (hb : b ∈ B) :
    ∃ j ∈ range (m+1), ∀ c ∈ C, ∀ b' ∈ B, sensor j (c,b') ≠ sensor j (x,b) := by
  have hdv : r ≤ ‖x-z‖ := by rwa [← dist_eq_norm]
  obtain ⟨j,hj,H⟩ := hB b hb (x-z)
    (norm_pos_iff.mp (hr.trans_le hdv)) (hp.trans hdv)
  refine ⟨j,mem_range.mpr (Nat.lt_succ_of_le hj),?_⟩
  intro c hc b' hb' eq
  have hm : (j : ℝ) ≤ (m:ℝ)+1 := by exact_mod_cast (show j ≤ m + 1 by omega)
  have eq' : b + j • (x-z) - b' = j • (c-z) := by
    change b' + j • c = b + j • x at eq
    rw [smul_sub,smul_sub,← add_sub_assoc,← eq]
    abel
  apply not_le.mpr (H _ hb')
  rw [dist_eq_norm,eq',← Nat.cast_smul_eq_nsmul ℝ,norm_smul,Real.norm_eq_abs,
    abs_of_nonneg (Nat.cast_nonneg j),← dist_eq_norm]
  calc
    _ ≤ ((m:ℝ)+1) * (ε / ((m:ℝ)+1) * r) :=
       mul_le_mul hm (hd c hc).le dist_nonneg (by positivity)
    _ = ε * r := by field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_left hdv hε.le

theorem sensors [FiniteDimensional ℝ E] (m : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ N : ℕ, 0 < N ∧ ∀ (A B : Finset E) (ρ : ℝ), separated A ρ →
      rejects B m ε ρ → 1 < #A → Detects (range (m+1)) B sensor N A := by
  let u := min 1 (ε / ((m:ℝ)+1))
  have hu : 0 < u := by unfold u; positivity
  obtain ⟨N,hn,hu'⟩ := light_ball (E := E) hu
  refine ⟨N,hn,?_⟩
  intro A B ρ sep rej ha
  obtain ⟨r,hr,hp,⟨z,hz,hbig⟩,hfar⟩ := radius ha sep
  obtain ⟨C,hC,hc,hcnt,hd⟩ := hu' A z r hr hbig
  obtain ⟨a,haa⟩ := id hc
  have hF := hfar a (hC haa)
  have hss : C ⊂ A := by
    refine ⟨hC,fun h => ?_⟩
    have hf : (far A a r).Nonempty := card_pos.mp (by omega)
    obtain ⟨x,hx⟩ := hf
    have hle := (hd x (h (mem_filter.mp hx).1) a haa).trans_le
      (mul_le_mul_of_nonneg_right (show u ≤ 1 from min_le_left _ _) hr.le)
    rw [one_mul] at hle
    exact (not_le.mpr hle) (mem_filter.mp hx).2
  refine ⟨C,far A a r,hc,hss,filter_subset _ _,hcnt,hF,?_⟩
  intro x hx
  exact off_cluster rej hε hr hp (fun c h => (hd c h a haa).trans_le
    (mul_le_mul_of_nonneg_right (min_le_right _ _) hr.le)) (mem_filter.mp hx).2

end AdditiveGrowth
