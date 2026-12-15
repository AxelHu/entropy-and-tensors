import PlaneDiameter.Bracket

/-! Gap-free discretization on circular segments, and barycentric angular interpolation. -/
noncomputable section
open Finset Set Complex
open scoped Real
namespace PlaneDiameter
set_option maxHeartbeats 1800000
variable {ι κ τ : Type} [Fintype ι] [Fintype κ] [Fintype τ]

lemma angular_mean {w : κ → ℝ} (hw : Law w) {f : κ → ℝ} {x h R : ℝ}
    (hmean : avg w f=x) (hdiam : ∀ i j, |f i-f j| ≤ h)
    (c z : ℂ) (hz : ‖z‖ ≤ R) :
    dist (c+turn x*z) (∑ i, w i • (c+turn (f i)*z)) ≤ R*h^2/8 := by
  have hr : 0 ≤ R := (norm_nonneg _).trans hz
  have hn : (Finset.univ : Finset κ).Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro hempty
    have hh := hw.sum
    rw [hempty,sum_empty] at hh
    norm_num at hh
  obtain ⟨i,_,hi⟩ := exists_min_image _ f hn
  have hb (j) : f j ∈ Icc (f i) (f i+h) :=
    ⟨hi _ (mem_univ j),by linarith [(abs_le.mp (hdiam j i)).2]⟩
  have hv := popoviciu hw hmean hb
  refine (tangent_mean hw hmean _ (turn x*I*z) _ (C:=R/2) ?_).trans ?_
  · intro j
    have id : c+turn (f j)*z - (c+turn x*z) - (f j-x) • (turn x*I*z) =
        (turn (f j) - turn x - (f j-x) • (turn x*I))*z := by
      rw [Complex.real_smul,Complex.real_smul]; ring
    erw [id,norm_mul]
    apply (mul_le_mul (turn_tan x (f j)) hz (norm_nonneg _) (by positivity)).trans_eq
    ring
  · have ha : avg w (fun j => (f j-x)^2) ≤ h^2/4 := by
      apply hv.trans
      nlinarith [sq_nonneg (x-f i-h/2)]
    linarith [mul_le_mul_of_nonneg_left ha hr]

def ArcMesh (X G : Set ℂ) (s : ℝ) :=
  ∀ x ∈ X, ∃ (a b r : ℝ) (c z : ℂ), ‖z‖ ≤ 1 ∧
    c+turn a*z ∈ G ∧ c+turn b*z ∈ G ∧ a < b ∧ b-a ≤ s ∧
    r ∈ Icc a b ∧ x=c+turn r*z

lemma mesh_blend {X G : Set ℂ} {s : ℝ} (h : ArcMesh X G s) :
    Blend X G Bool (s^2/8) := by
  intro x hx
  obtain ⟨a,b,r,c,z,hz,ha,hb,hab,hs,hr',rfl⟩ := h x hx
  obtain ⟨w,hw,hm⟩ := bracket hab hr'
  refine ⟨w,fun i => c+turn (ends a b i)*z,hw,?_,?_⟩
  · intro i
    cases i
    · exact ha
    · exact hb
  · have hd (i j : Bool) : |ends a b i-ends a b j| ≤ s := by
      cases i <;> cases j <;> simp only [ends,if_true, Bool.false_eq_true,if_false,abs_le] <;> constructor <;> linarith
    simpa only [one_mul] using angular_mean hw hm hd c z hz
