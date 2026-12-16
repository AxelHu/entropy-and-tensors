import PeakPressure.Criterion

/-! Existence and uniqueness of the two roots, using only the strip ceiling and the finite test. -/
noncomputable section
open Finset
namespace PeakPressure
set_option maxHeartbeats 1200000
variable {ι : Type*}

theorem dy_cts : Continuous dy := by
  have he : dy = fun x => Real.exp (Real.log 2*x) :=
    funext fun _ => Real.rpow_def_of_pos (by norm_num) _
  rw [he]
  exact Real.continuous_exp.comp (continuous_const.mul continuous_id)

theorem front_cts (a b : ι → ℝ) (i : ι) : Continuous fun s => front a b s i := by
  refine continuous_if_le (f:=fun _ : ℝ => 1) (g:=fun s => s)
    (f':=fun s => (s-1)*a i+b i) (g':=fun s => s*b i)
    continuous_const continuous_id ?_ ?_ ?_
  · exact (((continuous_id.sub continuous_const).mul continuous_const).add continuous_const).continuousOn
  · exact (continuous_id.mul continuous_const).continuousOn
  · intro s he;dsimp at he ⊢;rw [← he];ring

theorem back_cts (a b : ι → ℝ) (d : ℝ) (i : ι) : Continuous fun s => back a b s d i :=
  continuous_const.add ((continuous_id.sub continuous_const).mul continuous_const)

variable [Fintype ι] [Nonempty ι] {a b : ι → ℝ} {d s : ℝ} {K : Set (ℝ × ℝ)}

omit [Nonempty ι] in
theorem root_between {P : ℝ → ι → ℝ} (hp : ∀ i, Continuous (fun s => P s i))
    {u v : ℝ} (h : u ≤ v)
    (hhi : ∑ i, dy (-P v i) ≤ 1) (hlo : 1 ≤ ∑ i, dy (-P u i)) :
    ∃ r : ℝ, r ∈ Set.Icc u v ∧ ∑ i, dy (-P r i) = 1 := by
  have hc : Continuous fun x => ∑ i, dy (-P x i) :=
    continuous_finset_sum _ fun i _ => dy_cts.comp (hp i).neg
  exact intermediate_value_Icc' h hc.continuousOn ⟨hhi,hlo⟩

theorem root_pair (ha : ∀ i, 0 < a i) (hb : ∀ i, 0 < b i)
    (hd : 0 ≤ d) (ht : test a b K d) (hs : upper K (1+d)) :
    ∃ s₁ s₂ : ℝ, 0 ≤ max s₁ s₂ ∧ max s₁ s₂ ≤ 1+d ∧
      ∑ i, dy (-front a b s₁ i) = 1 ∧ ∑ i, dy (-back a b s₂ d i) = 1 := by
  have hz : (0:ℝ) ≤ 1+d := by positivity
  have he := not_not.mp (fun h => not_rich hz hs (witness ht hb hd le_rfl h))
  let i₀ : ι := Classical.ofNonempty
  have h0 : 1 ≤ ∑ i, dy (-front a b 0 i) := by
    refine le_trans ?_ (single_le_sum (f:=fun i => dy (-front a b 0 i))
      (fun i _ => (dy_pos _).le) (mem_univ i₀))
    norm_num [front]
  obtain ⟨s₁,h₁,hf⟩ := root_between (P:=front a b) (front_cts a b) hz he.1 h0
  let L := d-d*a i₀/b i₀
  have hl : L ≤ 1+d := by
    unfold L
    linarith [div_nonneg (mul_nonneg hd (ha i₀).le) (hb i₀).le]
  have hL : 1 ≤ ∑ i, dy (-back a b L d i) := by
    refine le_trans ?_ (single_le_sum (f:=fun i => dy (-back a b L d i))
      (fun i _ => (dy_pos _).le) (mem_univ i₀))
    have h₀ : back a b L d i₀ = 0 := by
      unfold back L
      linarith [div_mul_cancel₀ (d*a i₀) (hb i₀).ne']
    simp [h₀]
  obtain ⟨s₂,h₂,hg⟩ := root_between (P:=fun x => back a b x d)
    (back_cts a b d) hl he.2 hL
  exact ⟨s₁,s₂, h₁.1.trans (le_max_left _ _),max_le h₁.2 h₂.2,hf,hg⟩

theorem roots_unique (ha : ∀ i, 0 < a i) (hb : ∀ i, 0 < b i)
    {s₁ s₂ t₁ t₂ : ℝ} (hf : ∑ i, dy (-front a b s₁ i) = 1)
    (hg : ∑ i, dy (-back a b s₂ d i) = 1) (hf' : ∑ i, dy (-front a b t₁ i) = 1)
    (hg' : ∑ i, dy (-back a b t₂ d i) = 1) :
    s₁ = t₁ ∧ s₂ = t₂ := by
  have h₁ := fun {u v : ℝ} => price_test (P:=front a b) (s:=u) (t:=v)
    (fun _ _ h => front_strict ha hb h)
  have h₂ := fun {u v : ℝ} => price_test (P:=fun x => back a b x d) (s:=u) (t:=v)
    (fun _ _ h => back_strict a d hb h)
  exact ⟨le_antisymm ((h₁ hf).mp hf'.le) ((h₁ hf').mp hf.le),
    le_antisymm ((h₂ hg).mp hg'.le) ((h₂ hg').mp hg.le)⟩

end PeakPressure
