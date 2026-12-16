import SlopeClouds.Profile

noncomputable section
namespace SlopeClouds
open Finset Metric Filter Topology
open scoped Classical NNReal ENNReal

def admission (Y : Set ℝ) (a : ℝ → ℝ → Prop) (s : ℝ) : Prop :=
  0 ≤ s ∧ ∃ C ρ : ℝ, 0 < C ∧ 0 < ρ ∧ ρ ≤ 1 ∧
  ∀ z ∈ Y, ∀ R r : ℝ, 0 < r → r ≤ R → a R r → R < ρ →
    (N (Y ∩ closedBall z R) r : ℝ) ≤ C * (R/r)^s

def price (Y : Set ℝ) (a : ℝ → ℝ → Prop) := sInf {s | admission Y a s}
def spectrum (Y : Set ℝ) (θ : ℝ) := price Y (fun R r => r = R^(1/θ))
def gap (Y : Set ℝ) (δ : ℝ) := price Y (fun R r => r ≤ R^(1+δ))
def quasi (Y : Set ℝ) := sSup {s | ∃ δ : ℝ, 0 < δ ∧ gap Y δ = s}

variable {Y : Set ℝ} {v θ δ s : ℝ} {a b : ℝ → ℝ → Prop}

lemma one_allowed (Y : Set ℝ) (a : ℝ → ℝ → Prop) : admission Y a 1 := by
  refine ⟨by norm_num,5,1,by norm_num,by norm_num,le_rfl,?_⟩
  intro z _ R r hr h _ _
  rw [Real.rpow_one]
  exact ambient z Y hr h

lemma price_le (h : admission Y a s) : price Y a ≤ s :=
  csInf_le ⟨0,fun _ h => h.1⟩ h

lemma le_price (h : ∀ e : ℝ, admission Y a e → s ≤ e) : s ≤ price Y a :=
  le_csInf ⟨1,one_allowed Y a⟩ h

lemma price_mono (Y : Set ℝ) (h : ∀ R r : ℝ, 0 < r → r ≤ R → R < 1 → a R r → b R r) :
    price Y a ≤ price Y b := by
  apply le_price
  rintro e ⟨h₀,C,ρ,hC,hρ,hρ',hc⟩
  apply price_le
  refine ⟨h₀,C,ρ,hC,hρ,hρ',?_⟩
  intro z hz R r hr he ha ht
  exact hc z hz R r hr he (h _ _ hr he (ht.trans_le hρ') ha) ht

lemma price_far (hv : 4 ≤ v) (a : ℝ → ℝ → Prop) : price (imageAt v) a ≤ 1/2 := by
  apply price_le
  refine ⟨by norm_num,16,1/3,by norm_num,by norm_num,by norm_num,?_⟩
  intro z hz R r hr he _ hR
  exact upper_far hv hz hr he hR

lemma spectrum_lower (hv : v ∈ Set.Ioo (0:ℝ) 1) (hθ : θ ∈ Set.Ioo (0:ℝ) 1) :
    lower θ ≤ spectrum (imageAt v) θ := by
  apply le_price
  rintro e ⟨_,C,ρ,_,hρ,hρ',hc⟩
  by_contra! h
  obtain ⟨n,hn⟩ := q_small hρ
  obtain ⟨p,hg,hp⟩ := (((scale_diverges hθ (sub_pos.mpr h)).eventually
    (eventually_gt_atTop (192*C))).and (eventually_ge_atTop (max 3 n))).exists
  obtain ⟨j,hj⟩ := select hv p
  have hp' : 3 ≤ p := (max_le_iff.mp hp).1
  have hq := q_pos (6*p)
  have hu := Real.rpow_pos_of_pos hq (1/θ)
  have hR : q (6*p) < ρ := (q_anti (show n ≤ 6*p by omega)).trans_lt hn
  have hh := hc _ (center_mem hp' hj) _ _ hu (fine_le hθ hq (q_le_one _)) rfl hR
  have hZ : 0 < scales θ (q (6*p)) := div_pos hq hu
  rw [Real.rpow_sub hZ] at hg
  have hl := (lt_div_iff₀ (Real.rpow_pos_of_pos hZ e)).mp hg
  have hf := lower_cover hθ hp' hj
  unfold scales at hl hf
  linarith

lemma spectrum_good (hv : v ∈ Set.Ioo (0:ℝ) 1) (hθ : θ ∈ Set.Ioo (0:ℝ) 1) :
    1/2 < spectrum (imageAt v) θ := (lower_gt hθ).trans_le (spectrum_lower hv hθ)

lemma spectrum_full (hv : v ∈ Set.Ioo (0:ℝ) 1) (hθ : θ ∈ Set.Ioo (0:ℝ) 1)
    (he : 6/7 ≤ θ) : spectrum (imageAt v) θ = 1 := by
  have h : 1 ≤ excess θ :=
    (one_le_div (mul_pos (by norm_num) (sub_pos.mpr hθ.2))).mpr (by linarith)
  have hl : lower θ = 1 := min_eq_left (by linarith : 1 ≤ (1+excess θ)/2)
  exact le_antisymm (price_le (one_allowed _ _)) (hl ▸ spectrum_lower hv hθ)

end SlopeClouds
