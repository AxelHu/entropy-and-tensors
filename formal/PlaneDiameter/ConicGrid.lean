import PlaneDiameter.Conic
import PlaneDiameter.ConicData

noncomputable section
open Set Complex
open scoped Real
namespace PlaneDiameter.Conic

private def good (p : Point) : Prop :=
  0 < p.den ∧ 0 ≤ p.x + (p.den : ℤ) ∧ |2*p.y| ≤ (p.den : ℤ) ∧
  (p.x+(p.den : ℤ))^2 + 3*p.y^2 = 3*(p.den : ℤ)^2

private instance (p : Point) : Decidable (good p) := by unfold good; infer_instance

private theorem seed_good : ∀ k : Fin 72, good (seed k) := by decide +kernel

private lemma rotate_good (j : Fin 3) {p : Point} (h : good p) :
    turn (center j) * toC p ∈ core := by
  obtain ⟨hd, hx, hy, he⟩ := h
  have h3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have h3pos : 0 < Real.sqrt 3 := by positivity
  have hD : (0:ℝ) < p.den := by exact_mod_cast hd
  have hE : ((p.x : ℝ)+p.den)^2 + 3*(p.y : ℝ)^2 = 3*(p.den : ℝ)^2 := by exact_mod_cast he
  have hX : 0 ≤ (p.x : ℝ)+p.den := by exact_mod_cast hx
  have hY : |2*(p.y:ℝ)| ≤ (p.den : ℝ) := by exact_mod_cast hy
  let u := toC p + ((1 / Real.sqrt 3 : ℝ) : ℂ)
  have hr : u.re = ((p.x:ℝ)+p.den)/((p.den:ℝ)*Real.sqrt 3) := by
    dsimp [u,toC,X]
    field_simp
  have hi : u.im = (p.y:ℝ)/(p.den:ℝ) := by simp [u,toC,Y]
  have hh : ‖u‖ = 1 := by
    apply (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp
    rw [Complex.sq_norm,Complex.normSq_apply,hr,hi]
    rw [← sq,← sq,div_pow,div_pow,mul_pow,h3]
    field_simp
    nlinarith only [hE]
  have hr' : 0 ≤ u.re := hr ▸ div_nonneg hX (by positivity)
  have hi' : |u.im| ≤ 1/2 := by
    rw [hi,abs_div,abs_of_pos hD,div_le_iff₀ hD]
    rw [abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)] at hY
    linarith
  have hh' := core_of_unit_patch j u hh hr' hi'
  have eq : turn (center j)*u + vertex j = turn (center j)*toC p := by
    dsimp [u,vertex,spoke]; ring
  rwa [eq] at hh'

private lemma turn120 :
    (turn (2*π/3)).re = -(1:ℝ)/2 ∧ (turn (2*π/3)).im = Real.sqrt 3/2 := by
  rw [turn_re,turn_imag,show 2*π/3 = 2*(π/3) by ring,Real.cos_two_mul,Real.sin_two_mul,
    Real.sin_pi_div_three,Real.cos_pi_div_three]
  constructor <;> ring

private lemma turn240 :
    (turn (2*π*2/3)).re = -(1:ℝ)/2 ∧ (turn (2*π*2/3)).im = -Real.sqrt 3/2 := by
  rw [show 2*π*2/3 = π+(π/3) by ring,turn_add,show turn π = -1 by exact Complex.exp_pi_mul_I]
  simp [turn_re,turn_imag,Real.sin_pi_div_three,Real.cos_pi_div_three]
  constructor <;> ring

lemma rotate_point (j : Fin 3) (p : Point) (hp : 0<p.den) :
    toC (rot j.val p) = turn (center j) * toC p := by
  have hP : (p.den:ℝ) ≠ 0 := by positivity
  have h3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hn : Real.sqrt 3 ≠ 0 := by positivity
  fin_cases j
  · simp [center,rot,turn]
  · change toC (rot 1 p) = turn (center 1) * toC p
    have he : center 1 = 2*π/3 := by simp [center]
    rw [he]
    apply Complex.ext
    · simp [rot,toC,X,Y,Complex.mul_re,turn120.1,turn120.2]
      field_simp
      linear_combination (norm := ring_nf) (p.y:ℝ) * h3
    · simp [rot,toC,X,Y,Complex.mul_im,turn120.1,turn120.2]
      field_simp
      ring
  · change toC (rot 2 p) = turn (center 2) * toC p
    have he : center 2 = 2*π*2/3 := by simp [center]
    rw [he]
    apply Complex.ext
    · simp [rot,toC,X,Y,Complex.mul_re,turn240.1,turn240.2]
      field_simp
      linear_combination (norm := ring_nf) -(p.y:ℝ) * h3
    · simp [rot,toC,X,Y,Complex.mul_im,turn240.1,turn240.2]
      field_simp
      ring

lemma node_den (i : Fin 216) : 0 < (node i).den := by
  have H : ∀ k : Fin 216, 0 < (node k).den := by decide +kernel
  exact H i

lemma node_core (i : Fin 216) : toC (node i) ∈ core := by
  let j : Fin 3 := ⟨i.val/72,by have := i.isLt; omega⟩
  let k : Fin 72 := ⟨i.val%72,Nat.mod_lt _ (by decide)⟩
  change toC (rot j.val (seed k.val)) ∈ core
  rw [rotate_point j _ (seed_good k).1]
  exact rotate_good j (seed_good k)
end PlaneDiameter.Conic
