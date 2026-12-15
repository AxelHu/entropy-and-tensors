import SimilarityDimension.Popular
import SimilarityDimension.Prices

/-! Applying a uniform small-ball bound to a list of likely fine cells in one bounded coarse region. -/

noncomputable section
namespace SimilarityDimension
open Finset
open scoped Classical
open PadicOverlap PadicOverlap.Law DiagonalOverlap DiagonalDimension

open Module
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {Ω K : Type*} [Fintype Ω]

open Real
variable {Γ : Type*} [Fintype Γ] {μ : Law Ω} {ν : Law Γ}
    {X : Ω → E} {Y : Γ → E} {G : Γ → Prop} {R C s B A : ℝ}


def crowd (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] (R : ℝ) :=
  (2*R+3) ^ finrank ℝ E

omit [FiniteDimensional ℝ E] in
lemma crowd_pos (hR : 0 ≤ R) : 0 < crowd E R := by unfold crowd; positivity

def Heavy (μ : Law Ω) (X : Ω → E) (s A : ℝ) :=
  Popular μ (fun w => bucket (X w)) (fun w => cellAt (s^2) (X w)) A

def reaches (μ : Law Ω) (X : Ω → E) (s A C : ℝ) (z : E) :=
  ∃ w, Heavy μ X s A w ∧ ‖X w-z‖ ≤ C*s^2

def Narrow (ν : Law Γ) (Y : Γ → E) (G : Γ → Prop) (r B : ℝ) :=
  ∀ z, pct ν (fun w => G w ∧ ‖Y w-z‖ ≤ r) ≤ B

lemma list_ball (μ : Law Ω) (X : Ω → E) (A : ℝ) (hR : 0 ≤ R) (hC : 0 ≤ C)
    (hs : 0 < s) (hs' : s ≤ 1) (z : E) (hB : 0 ≤ B)
    (hc : ∀ w, G w → ‖Y w-z‖ ≤ R)
    (hh : Narrow ν Y G ((C+finrank ℝ E)*s^2) B) :
    pct ν (fun w => G w ∧ reaches μ X s A C (Y w)) ≤ crowd E (C+R)*(exp A*B) := by
  obtain ⟨S,hS,hl⟩ := near_box z (add_nonneg hC hR)
  refine le_trans (popular_list μ (fun x => bucket (X x)) (fun x => cellAt (s^2) (X x)) A S
    (fun y w => G w ∧ ‖Y w-X y‖ ≤ (C+finrank ℝ E)*s^2)
    hB (fun y => hh (X y)) ?_) (mul_le_mul_of_nonneg_right hS (by positivity))
  rintro w ⟨hw,y,hy,he⟩
  refine ⟨y,hl _ ?_,hy,fun v hv => ⟨hw,?_⟩⟩
  · refine (norm_sub_le_norm_sub_add_norm_sub _ (Y w) _).trans (add_le_add ?_ (hc w hw))
    exact he.trans (mul_le_of_le_one_right hC (pow_le_one₀ hs.le hs'))
  rw [norm_sub_rev]
  refine (norm_sub_le_norm_sub_add_norm_sub _ (X y) _).trans ?_
  have hi := cell_bound (sq_pos_of_pos hs) hv
  linarith only [hi,he]

lemma rare_ball (x : Ω) (hC : 0 ≤ C) (hs : 0 < s) (z : E) :
    pct (post μ (fun y => bucket (X y)) x)
      (fun y => (bucket (X y)=bucket (X x) ∧ ¬ Heavy μ X s B y) ∧ ‖X y-z‖ ≤ C*s^2) ≤
      crowd E C * exp (-B) := by
  obtain ⟨S,hS,hc⟩ := near_box ((s^2)⁻¹ • z) hC
  refine le_trans (pct_union S
    (fun i y => bucket (X y)=bucket (X x) ∧ ¬ Heavy μ X s B y ∧ cellAt (s^2) (X y)=i)
    ?_ (fun _ _ => rare_one (s:=B) (k:=fun y => bucket (X y)) (f:=fun y => cellAt (s^2) (X y)) _))
    (mul_le_mul_of_nonneg_right hS (exp_pos _).le)
  rintro y ⟨⟨h1,h2⟩,h3⟩
  refine ⟨_,hc ((s^2)⁻¹ • X y) ?_,h1,h2,rfl⟩
  rw [←smul_sub,norm_smul,Real.norm_of_nonneg (by positivity),inv_mul_le_iff₀ (by positivity),mul_comm]
  exact h3


lemma rare_reaches (μ : Law Ω) (X : Ω → E) (A B : ℝ) (hC : 0 ≤ C)
    (hs : 0 < s) (hs' : s ≤ 1) (z : E) :
    pct μ (fun y => ¬ Heavy μ X s B y ∧ reaches μ X s A C (X y + z)) ≤
      (crowd E (C+finrank ℝ E))^2 * exp (A-B) := by
  let k (x : Ω) := bucket (X x)
  let a := (finrank ℝ E:ℝ)
  have ha : 0 ≤ a := by unfold a; positivity
  have hb := crowd_pos (E:=E) (add_nonneg hC ha)
  rw [pct_disintegrate μ k]
  refine le_trans (mean_le _ fun x hx => ?_) (mean_const _ _).le
  let G (y : Ω) := k y=k x ∧ ¬ Heavy μ X s B y
  let Y (y : Ω) := X y+z
  have hh : Narrow (post μ k x) Y G ((C+a)*s^2) (crowd E (C+a)*exp (-B)) := by
    intro u
    refine (pct_mono _ fun y hy => ?_).trans
      (rare_ball (μ:=μ) (X:=X) (B:=B) x (add_nonneg hC ha) hs (u-z))
    exact ⟨hy.1,by rw [show X y-(u-z)=Y y-u by unfold Y;abel];exact hy.2⟩
  have h : ∀ y, G y → ‖Y y-Y x‖ ≤ a := by
    intro y hy
    rw [show Y y-Y x = X y-X x by unfold Y;abel]
    exact bucket_bound hy.1
  refine (pct_le_of _ fun y hy he => ?_).trans
    ((list_ball μ X A ha hC hs hs' (Y x) (by positivity) h hh).trans_eq ?_)
  · exact ⟨⟨((post_pos μ k hx).mp hy).2,he.1⟩,he.2⟩
  rw [sub_eq_add_neg,exp_add];unfold a;ring

end SimilarityDimension
