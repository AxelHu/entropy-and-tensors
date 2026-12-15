import PolygonStar.Rebate
import PlanarStar.Balanced

/-! Extend the contact charge to degenerate triangles. -/
open Real Finset PlanarStar Filter Topology
open PlanarStar.Panel (Vec)
noncomputable section
namespace PolygonStar.Contact
set_option maxHeartbeats 1350000
variable {ι : Type} [Fintype ι]

def reward (x a : ι → ℝ) (z : Vec 2) :=
  7/10*(gram K x a + normSq z)

lemma reward_ok (x a : ι → ℝ) (z : Vec 2) : 0 ≤ reward x a z := by
  have hg := gram_K_nonneg x a
  unfold reward
  rw [normSq_eq]
  positivity

private lemma bill_step {u v : ℝ} (hu : u ≤ v) (D t k f g y z : ℝ)
    (hl : t ≤ 2) (ht : t = 0 ∨ t ≠ 0) :
    bill u D t k f g y z + (if t=0 then 7/10*(v-u) else 0) ≤
      bill v D t k f g y z := by
  unfold bill
  rcases ht with rfl|ht
  · rw [if_pos rfl];simp only [div_zero];linarith
  · rw [if_neg ht]
    nlinarith [mul_nonneg (sub_nonneg.mpr hl) (sub_nonneg.mpr hu)]

theorem strict (x a : ι → ℝ) (z : Vec 2) {β γ : ℝ} (hi : Inside (β/2) β γ) :
    masses β γ 0*reward x a z ≤
      ∑ i : Fin 3, masses β γ i * test x a z (θ β γ i) 0 := by
  obtain ⟨u,v,hu,hv,S⟩ := setup_exists hi
  obtain ⟨c,hc,hd⟩ := lift S.light x a
  have hq := S.refund c z (nonneg hu hv (vector (PolygonStar.site u v) c z))
  have he (i) : point β γ c z i = field x a z (θ β γ i) := by
    rw [point,field,hc]
  simp only [he,show θ β γ 0 = 0 from rfl] at hq
  let cost i := bill (gram G (θ β γ) c) (normSq z) (chord 0 (θ β γ i)) (G 0 (θ β γ i))
    (field x a z (θ β γ i)) (field x a z 0) (PlanarStar.dot z (θ β γ i)) (PlanarStar.dot z 0)
  have hp (i : Fin 3) : cost i + (if i=0 then 7/10*(gram K x a - gram G (θ β γ) c) else 0)
      ≤ test x a z (θ β γ i) 0 := by
    have ht : chord 0 (θ β γ i) = 0 ↔ i = 0 := by
      constructor
      · intro ht; by_contra hn;exact (S.light 0 i (Ne.symm hn)).ne' ht
      · rintro rfl; change chord 0 0 = _; simp [chord]
    have hs := bill_step hd (normSq z) _ (G 0 (θ β γ i)) (field x a z (θ β γ i))
      (field x a z 0) (PlanarStar.dot z (θ β γ i)) (PlanarStar.dot z 0)
      (chord_bounds 0 (θ β γ i)).2 (em _)
    simp only [ht] at hs
    exact hs
  have hf := sum_le_sum (s:=univ) (fun i _ => mul_le_mul_of_nonneg_left (hp i) (hi.mp i))
  simp only [mul_add,mul_ite,mul_zero,sum_add_distrib,sum_ite_eq',mem_univ,if_true] at hf
  change _ ≤ ∑ i : Fin 3, masses β γ i * cost i at hq
  unfold reward
  linarith

theorem open_face (x a : ι → ℝ) (z : Vec 2) {β γ : ℝ} (hi : Inside (β/2) β γ) :
    sin (2*(γ-β))*reward x a z ≤ three (test x a z) 0 β γ := by
  have ht := strict x a z hi
  simp [Fin.sum_univ_succ,masses,θ,div_mul_eq_mul_div,← add_div] at ht
  have hd := (div_le_div_iff_of_pos_right hi.den).mp ht
  unfold three
  rw [mul_zero,sin_two_mul,sin_two_mul,sin_two_mul]
  linarith

theorem closed_face (x a : ι → ℝ) (z : Vec 2) {β γ : ℝ}
    (h₁ : 0 ≤ β) (h₂ : β ≤ γ) (h₃ : γ ≤ π/2) :
    sin (2*(γ-β))*reward x a z ≤ three (test x a z) 0 β γ := by
  let q := fun t s r : ℝ => s+t*(r-s)
  have hc (s r : ℝ) : Continuous fun t => q t s r := by unfold q;fun_prop
  let f := fun t => three (test x a z) 0 (q t β β₀) (q t γ γ₀) -
       sin (2*(q t γ γ₀-q t β β₀))*reward x a z
  have hf : Continuous f := by
    have ht := @cont_test ι _ ℝ _ x a z
    unfold f three
    fun_prop (disch := assumption)
  have hl : Tendsto f (𝓝[>] (0:ℝ))
      (𝓝 (three (test x a z) 0 β γ-sin (2*(γ-β))*reward x a z)) := by
    simpa [f,q] using (hf.tendsto 0).mono_left (nhdsWithin_le_nhds (s:=Set.Ioi 0))
  refine sub_nonneg.mp (ge_of_tendsto hl ?_)
  filter_upwards [self_mem_nhdsWithin, (eventually_lt_nhds zero_lt_one).filter_mono
    (nhdsWithin_le_nhds (s:=Set.Ioi (0:ℝ)))] with t ht ht'
  have hi : 0 < t := ht
  have hs (s s' r r' : ℝ) (h : s ≤ s') (k : r < r') : q t s r < q t s' r' := by
    unfold q
    linarith [mul_nonneg (sub_nonneg.mpr ht'.le) (sub_nonneg.mpr h),mul_pos hi (sub_pos.mpr k)]
  have hp : 0 < q t β β₀ := by simpa [q] using hs _ _ _ _ h₁ (inside₀.a0.trans inside₀.ab)
  exact sub_nonneg.mpr (open_face x a z ⟨by linarith,by linarith,
    hs _ _ _ _ h₂ inside₀.bc,by simpa [q] using hs _ _ _ _ h₃ inside₀.cp⟩)
end PolygonStar.Contact
