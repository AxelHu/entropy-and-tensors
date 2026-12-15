import PlaneDiameter.Knots

/-! Finite interface: exact entries, integer row inequalities and finite containments. No unknown intermediate angles occur. -/
noncomputable section
open Finset Set Complex
open scoped Real
namespace PlaneDiameter
set_option maxHeartbeats 1800000
variable {ι κ τ : Type} [Fintype ι] [Fintype κ] [Fintype τ]

def Panels (G : Set ℂ) (s : ℝ) (k : Param) (θ : ℝ) :=
  ∀ j, Marks G s (opposite k θ j) 1 (angle k θ j-beta θ) (2*beta θ) ∧
    Marks G s 0 (radius (beta θ)) (angle k θ j+2*beta θ) (θ*(1-k j))

def Tables : Prop :=
  LowerTest core ∧ ∀ (n : ℕ), 1 ≤ n → n ≤ 28 → ∀ (k : Param), Mesh (tiles n) k →
    ∃ G : Set ℂ, Panels G (n/500) k (stamp n) ∧ UpperTest G (budget - stamp n/500)

lemma outer_span {k : Param} (hk : Triangle k) (j : Fin 3) :
    slope k (j+1) - slope k j = 1/3 - k j := by
  have h := hk.sum
  rw [Fin.sum_univ_three] at h
  unfold slope
  rw [add_sub_cancel_right]
  have he (i : Fin 3) : k (i+1)+k (i-1)+k i=1 := by
    fin_cases i
    · change k 1 + k 2 + k 0 = 1
      linarith
    · change k 2 + k 0 + k 1 = 1
      linarith
    · exact h
  linarith [he j]

lemma cover_table {G : Set ℂ} {s θ : ℝ} {k : Param} (hs : 0<s)
    (hk : Triangle k) (hθ : θ∈Set.Icc (0:ℝ) π) (hh : Panels G s k θ) :
    ArcMesh (trace k θ) G s := by
  rintro _ ⟨j,t,⟨ht,rfl⟩|⟨ht,rfl⟩⟩
  · have hp : (t+1)/2∈Set.Icc (0:ℝ) 1 := by
      constructor <;> linarith [(abs_le.mp ht).1,(abs_le.mp ht).2]
    have he : xArc k j t θ = opposite k θ j+
        turn (angle k θ j-beta θ+(t+1)/2*(2*beta θ))*1 := by
      rw [xArc,opposite,angle,mul_one,add_comm (-radial _ _),← sub_eq_add_neg]
      have h₁ : center j + t*π/6+innerSlope k j t*θ =
          center j + slope k j*θ-beta θ+(t+1)/2*(2*beta θ) := by
        unfold innerSlope beta
        ring
      rw [h₁]
    rw [he]
    exact from_marks hs (norm_one.le) (hh j).1 hp
  · have hr : ‖((radius (beta θ):ℝ):ℂ)‖ ≤ 1 := by
      rw [norm_real,Real.norm_eq_abs]
      exact (radius_abs (beta_ok hθ)).trans (by norm_num)
    have he : yArc k j t θ =
        0+turn (angle k θ j+2*beta θ+t*(θ*(1-k j)))*(radius (beta θ):ℂ) := by
      have h₁ : center j + π/3+outer k j t*θ =
          angle k θ j+2*beta θ+t*(θ*(1-k j)) := by
        unfold angle outer beta
        rw [show slope k (j+1) = 1/3-k j+slope k j by linarith [outer_span hk j]]
        ring
      rw [yArc,h₁,radial,Complex.real_smul,zero_add,mul_comm]
    rw [he]
    exact from_marks hs hr (hh j).2 ht

theorem Tables.tests (h : Tables) : Tests := by
  refine ⟨h.1,fun n h₁ h₂ k hk => ?_⟩
  obtain ⟨G,hm,hg⟩ := h.2 n h₁ h₂ k hk
  have hn : (0:ℝ)<n := by exact_mod_cast (show 0<n by omega)
  exact ⟨G,cover_table (by positivity) hk.1 (stamp_range h₂) hm,hg⟩
