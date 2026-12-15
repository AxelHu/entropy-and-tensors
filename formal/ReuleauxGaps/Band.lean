import ReuleauxGaps.Mean

/-! Off-diagonal bounds after dividing by the first derivative at zero. -/

noncomputable section
open Set MeasureTheory
namespace ReuleauxGaps
set_option maxHeartbeats 900000

open Filter Topology
variable {A : ℝ → ℝ → ℝ}

def Narrow (A : ℝ → ℝ → ℝ) : Prop :=
  ∀ s ∈ half, ∀ t ∈ half, s ≤ t →
    (-(5/4)*(s/t) ≤ A s t - 1 ∧ A s t - 1 ≤ 1/2 * (s/t)) ∧
    (0 ≤ A t s ∧ A t s ≤ s/t)

lemma Narrow.small (ha : Narrow A) (s : ℝ) (hs : s ∈ half)
    (t : ℝ) (ht : t ∈ half) : |A s t| ≤ 3 := by
  rcases le_total s t with le|le
  · have h := (ha s hs t ht le).1
    have hb := (div_le_one ht.1).2 le
    rw [abs_le];constructor <;> linarith [h.1,h.2]
  · have h := (ha t ht s hs le).2
    rw [abs_of_nonneg h.1]
    linarith [h.2,(div_le_one hs.1).2 le]

lemma Narrow.symm_le (ha : Narrow A) (s : ℝ) (hs : s ∈ half)
    (t : ℝ) (ht : t ∈ half) (le : s ≤ t) :
    |A s t + A t s - 1| ≤ 3/2 * (s*t)/(max s t)^2 := by
  rw [max_eq_right le, abs_le, show 3/2 * (s*t)/t^2 = 3/2*(s/t) by
    have hv := ht.1;field_simp]
  obtain ⟨⟨a,b⟩,c,d⟩ := ha s hs t ht le
  constructor <;> linarith [div_pos hs.1 ht.1]

lemma Narrow.symm (ha : Narrow A) (s : ℝ) (hs : s ∈ half)
    (t : ℝ) (ht : t ∈ half) :
    |A s t + A t s - 1| ≤ 3/2 * (s*t)/(max s t)^2 := by
  rcases le_total s t with h|h
  · exact ha.symm_le s hs t ht h
  · rw [add_comm,max_comm, mul_comm s t]
    exact ha.symm_le t ht s hs h

lemma Narrow.limit (ha : Narrow A) (t : ℝ) (ht : t ∈ half) :
    Tendsto (fun s => A s t) (𝓝[>] 0) (𝓝 1) := by
  have h : Tendsto (fun s : ℝ => s/t) (𝓝[>] 0) (𝓝 0) := by
    simpa using (tendsto_nhdsWithin_of_tendsto_nhds
      (s:=Ioi (0:ℝ)) (tendsto_id : Tendsto (fun s : ℝ => s) (𝓝 0) (𝓝 0))).div_const t
  have hl : ∀ᶠ s in 𝓝[>] (0:ℝ),
      (1+ -(5/4)*(s/t)) ≤ A s t ∧ A s t ≤ 1+1/2*(s/t) := by
    filter_upwards [Ioo_mem_nhdsGT ht.1] with s hs
    obtain ⟨a,b⟩ := (ha s ⟨hs.1,hs.2.trans ht.2⟩ t ht hs.2.le).1
    constructor <;> linarith
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le'
    (by simpa using (h.const_mul (-(5/4))).const_add 1)
    (by simpa only [mul_zero,add_zero] using (h.const_mul (1/2)).const_add 1) (hl.mono (fun _ h => h.1))
      (hl.mono (fun _ h => h.2))
