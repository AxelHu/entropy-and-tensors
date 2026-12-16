import RotationClouds.Ambient

/-! The upper exponent at a gap parameter, and the quasi-Assouad dimension. -/
noncomputable section
namespace RotationClouds
open Finset Metric Filter Topology
open scoped Classical NNReal ENNReal

def admissible (K : Set Space) (δ s : ℝ) : Prop :=
  0 ≤ s ∧ ∃ C ρ : ℝ, 0 < C ∧ 0 < ρ ∧ ρ ≤ 1 ∧
  ∀ x ∈ K, ∀ R r : ℝ, 0 < r → r ≤ R → r ≤ R^(1+δ) → R < ρ →
    (N (K ∩ closedBall x R) r : ℝ) ≤ C * (R/r)^s

def localRate (K : Set Space) (δ : ℝ) := sInf {s | admissible K δ s}

def quasiAssouad (K : Set Space) := sSup {s | ∃ δ : ℝ, 0 < δ ∧ localRate K δ = s}

variable {K : Set Space} {δ ε : ℝ}

lemma three_admissible (K : Set Space) (δ : ℝ) : admissible K δ 3 :=
  ⟨by norm_num,125,1,by norm_num,by norm_num,le_rfl,
    fun x _ _ _ hr h _ _ => ambient x K hr h⟩

lemma local_le {s : ℝ} (hs : admissible K δ s) : localRate K δ ≤ s :=
  csInf_le ⟨0,fun _ h => h.1⟩ hs

lemma le_local {a : ℝ} (h : ∀ s, admissible K δ s → a ≤ s) : a ≤ localRate K δ :=
  le_csInf ⟨3,three_admissible K δ⟩ h

lemma local_le_dim (K : Set Space) (hδ : 0 < δ) : localRate K δ ≤ quasiAssouad K := by
  apply le_csSup _ (show localRate K δ ∈ {s | ∃ δ : ℝ, 0 < δ ∧ localRate K δ = s} from
    ⟨δ,hδ,rfl⟩)
  exact ⟨3,by rintro _ ⟨t,_,rfl⟩; exact local_le (three_admissible K t)⟩

lemma dim_le_three (K : Set Space) : quasiAssouad K ≤ 3 := by
  apply csSup_le (s:={s | ∃ δ : ℝ, 0 < δ ∧ localRate K δ = s}) ⟨localRate K 1,1,one_pos,rfl⟩
  rintro _ ⟨δ,_,rfl⟩
  exact local_le (three_admissible K δ)

lemma local_antitone (K : Set Space) : Antitone (localRate K) := by
  intro a b hb
  apply le_local
  rintro s ⟨hs,C,ρ,hC,hρ,hρ',hc⟩
  apply local_le
  refine ⟨hs,C,ρ,hC,hρ,hρ',?_⟩
  intro x hx R r hr h he hR
  exact hc x hx R r hr h (he.trans (Real.rpow_le_rpow_of_exponent_ge
    (hr.trans_le h) (hR.le.trans hρ') (by linarith))) hR

lemma tendsto_local (K : Set Space) :
    Tendsto (localRate K) (𝓝[>] 0) (𝓝 (quasiAssouad K)) := by
  apply tendsto_order.mpr
  constructor
  · intro a ha
    have he : ∃ δ, 0 < δ ∧ a < localRate K δ := by
      by_contra! h
      apply ha.not_ge
      apply csSup_le (s:={s | ∃ δ : ℝ, 0 < δ ∧ localRate K δ = s}) ⟨localRate K 1,1,one_pos,rfl⟩
      rintro _ ⟨t,ht,rfl⟩
      exact h t ht
    obtain ⟨t,ht,h⟩ := he
    filter_upwards [mem_nhdsWithin_of_mem_nhds (gt_mem_nhds ht)] with δ hδ
    exact h.trans_le (local_antitone K (show δ < t from hδ).le)
  · intro a ha
    filter_upwards [self_mem_nhdsWithin] with δ hδ
    exact (local_le_dim K hδ).trans_lt ha

end RotationClouds
