import SimilarityDimension.Recurrence
import SimilarityDimension.UniformGain

/-! Uniform exponential good pieces in ambient space and every hyperplane. -/

noncomputable section
namespace SimilarityDimension
open Finset
open scoped Classical
open PadicOverlap PadicOverlap.Law DiagonalOverlap DiagonalDimension

variable {A E : Type*} [Fintype A] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {m n : ℕ}

namespace SIFS
variable (D : SIFS A E)

open Module
variable [FiniteDimensional ℝ E]

variable {Γ : Set (Submodule ℝ E)} {γ θ t : ℝ}


open Real Filter Topology

def Good (Γ : Set (Submodule ℝ E)) (k : ℝ) :=
  ∃ c C : ℝ, 0 < c ∧ 0 ≤ C ∧ ∀ (V : Submodule ℝ E), V ∈ Γ → ∀ n : ℕ, ∀ t : ℝ,
    0 ≤ t → t ≤ n * D.low →
    Piece (D.law n) (D.shadowB V) (exp (-t)) (exp (C-k*t)) (exp (-c*t))

lemma nonpos_good {k : ℝ} (hk : k ≤ 0) : D.Good Γ k := by
  refine ⟨1,0,zero_lt_one,le_rfl,fun V _ n t ht _ => ⟨fun _ => True,by
    simpa using (exp_pos (-1*t)).le,fun z => ?_⟩⟩
  refine le_trans (mean_mono _ (g:=fun _ => (1:ℝ)) fun x => ?_) ?_
  · split <;> simp
  rw [mean_const,one_le_exp_iff]
  exact sub_nonneg.mpr (mul_nonpos_of_nonpos_of_nonneg hk ht)

lemma profitable {k : ℝ} (hk : k < γ) (hp : 0 ≤ γ)
    (hc : ∀ V ∈ Γ, ∀ U : E ≃ₗᵢ[ℝ] E, turn V U ∈ Γ)
    (hm : 0 < m) (h : ∀ V ∈ Γ, γ * (m * D.chi) + D.listCost + 1 ≤ D.proj V m) :
    D.Good Γ k := by
  obtain ⟨θ,hθ,he⟩ := D.choose_tilt m γ
  refine ⟨θ * (γ-k),γ * (m * D.high),mul_pos hθ (sub_pos.mpr hk),
    mul_nonneg hp (mul_nonneg (Nat.cast_nonneg _) D.high_pos.le),fun V hv n t _ ht => ?_⟩
  have hl := D.light_induct hm hc hp (fun U hu => he U (h U hu)) n V hv ht
  have hz := Light.piece hl hθ.le ((γ-k)*t)
  rw [←exp_add,show -θ*((γ-k)*t) = -(θ*(γ-k))*t by ring,show (γ-k)*t + (γ * (m * D.high)-γ*t) =
    γ * (m * D.high)-k*t by ring] at hz
  exact hz

omit [FiniteDimensional ℝ E] in
lemma choose_block {y : ℝ} (h : γ < y) (C : ℝ) :
    ∀ᶠ m : ℕ in atTop, γ * (m * D.chi) + D.listCost + 1 ≤ m * (y*D.chi) - C := by
  have hp := mul_pos (sub_pos.mpr h) D.chi_pos
  filter_upwards [tendsto_natCast_atTop_atTop.eventually
    (eventually_ge_atTop ((D.listCost + 1 + C)/((y-γ)*D.chi)))] with m hm
  have he := (div_le_iff₀ hp).mp hm
  linarith

theorem ambient_good {k : ℝ} (hk : k < D.dim) : D.Good {⊥} k := by
  by_cases h : k ≤ 0
  · exact D.nonpos_good h
  obtain ⟨γ,hγ,hy⟩ := exists_between hk
  have hf : ∀ᶠ m in atTop, γ * (m * D.chi) + D.listCost + 1 ≤ D.reading m := by
    obtain ⟨z,hz,hy'⟩ := exists_between hy
    have he : z * D.chi < D.s := by
      rw [←D.dim_chi]
      exact mul_lt_mul_of_pos_right hy' D.chi_pos
    filter_upwards [D.choose_block hz 0,D.reading_limit.eventually
      (lt_mem_nhds he),eventually_gt_atTop (0:ℕ)] with m hm hh hp
    have hu : z * D.chi * m < D.reading m :=
      (lt_div_iff₀ (Nat.cast_pos.mpr hp)).mp hh
    linarith
  obtain ⟨m,hp,hm⟩ := ((eventually_gt_atTop (0:ℕ)).and hf).exists
  refine D.profitable hγ ((not_le.mp h).trans hγ).le ?_ hp ?_
  · intro V hv U
    rw [Set.mem_singleton_iff] at hv ⊢
    subst V
    ext x
    simp
  · intro V hv
    rwa [Set.mem_singleton_iff.mp hv,proj_bot]

def lines (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] :=
  {V : Submodule ℝ E | ∃ v : E, ‖v‖ = 1 ∧ V = line v}

theorem hyperplane_good (hs : D.Strict) : ∃ ρ : ℝ, 0 < ρ ∧
    D.Good (lines E) (D.dim - 1 + ρ) := by
  obtain ⟨ρ,C,hp,_,he⟩ := D.uniform_gain hs
  have hh : D.dim - 1 + ρ/2 < D.dim - 1 + ρ := by linarith
  refine ⟨ρ/2,half_pos hp,?_⟩
  by_cases h : D.dim - 1 + ρ/2 ≤ 0
  · exact D.nonpos_good h
  obtain ⟨z,hz,hz'⟩ := exists_between hh
  obtain ⟨m,hm,hb⟩ := ((eventually_gt_atTop (0:ℕ)).and (D.choose_block hz' C)).exists
  refine D.profitable hz ((not_le.mp h).trans hz).le ?_ hm ?_
  · rintro _ ⟨v,hv,rfl⟩ U
    exact ⟨U.symm v,by rw [LinearIsometryEquiv.norm_map,hv],turn_line _ _⟩
  · rintro _ ⟨v,hv,rfl⟩
    exact hb.trans (he m v hv)

end SIFS

end SimilarityDimension
