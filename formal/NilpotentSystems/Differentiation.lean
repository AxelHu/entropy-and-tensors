import NilpotentSystems.Words
import NilpotentSystems.Steps

/-! A weighted unit step raises filtration by its full cost. -/
noncomputable section
namespace NilpotentSystems
open Set Filter Subgroup Group
open scoped BigOperators Classical commutatorElement

variable {J G : Type} [Group G] {w : J → ℕ}
  {n m k : ℕ} {f g a b : Input J → G}

lemma Expr.left_error (hf : Expr w n f) (hg : Expr w m g) (ha : Expr w (n+k) a) :
    Expr w (n+m+k) (⁅a*f,g⁆ * ⁅f,g⁆⁻¹) := by
  have hc := hf.bracket hg
  have he : ⁅a*f,g⁆ * ⁅f,g⁆⁻¹ =
      ⁅a,⁅f,g⁆⁆ * (⁅f,g⁆ * ⁅a,g⁆ * ⁅f,g⁆⁻¹) := by
    simp only [commutatorElement_def]
    group
  rw [he]
  exact ((ha.bracket hc).drop (by omega)).mul
    (hc.conjugate ((ha.bracket hg).drop (by omega)))

lemma Expr.error (hf : Expr w n f) (hg : Expr w m g)
    (ha : Expr w (n+k) a) (hb : Expr w (m+k) b) :
    Expr w (n+m+k) (⁅a*f,b*g⁆ * ⁅f,g⁆⁻¹) := by
  have he : ⁅a*f,b*g⁆ * ⁅f,g⁆⁻¹ =
      ⁅a*f,b⁆ * (b * (⁅a*f,g⁆ * ⁅f,g⁆⁻¹) * b⁻¹) * ⁅b,⁅f,g⁆⁆ := by
    simp only [commutatorElement_def]
    group
  rw [he]
  have h₁ := ((ha.drop (Nat.le_add_right _ _)).mul hf).bracket hb
  exact ((h₁.drop (by omega)).mul (hb.conjugate (hf.left_error hg ha))).mul
    ((hb.bracket (hf.bracket hg)).drop (by omega))

def grad (i : J) (f : Input J → G) (x : Input J) := f (x + unit i) * (f x)⁻¹

lemma letter_grad {p : Input J → ℕ} {c : G} (hc : c ∈ layer G (m+n))
    (hp : Token w n p) (i : J) : Expr w (m+w i) (grad i fun x => c ^ p x) := by
  obtain ⟨r,hr,hz,he⟩ := hp.step i
  have eq : (grad i fun x => c ^ p x) = fun x => c ^ r x := by
    ext x
    simp [grad,he,pow_add]
  rw [eq]
  by_cases hi : n < w i
  · simp only [hz hi,pow_zero]
    exact Expr.one _
  exact Expr.letter (layer_anti (by omega) hc) hr

lemma Expr.step (hf : Expr w n f) (i : J) :
    Expr w (n+w i) (NilpotentSystems.grad i f) := by
  induction hf with
  | one n =>
    have he : grad i (1 : Input J → G) = 1 := by ext;simp [grad]
    rw [he];exact one _
  | letter ha hp => exact letter_grad ha hp i
  | @mul n f g hf _ ih jk =>
    have he : grad i (f*g) = grad i f * (f * grad i g * f⁻¹) := by
      funext x
      simp only [grad,Pi.mul_apply,Pi.inv_apply];group
    rw [he]
    exact ih.mul (hf.conjugate jk)
  | @inv n f h ih =>
    have he : grad i f⁻¹ = f⁻¹ * (grad i f)⁻¹ * f⁻¹⁻¹ := by
      funext x
      simp only [grad,Pi.mul_apply,Pi.inv_apply];group
    rw [he];exact h.inv.conjugate ih.inv
  | @bracket n m f g h k ih jk =>
    convert h.error k ih jk using 1
    funext x
    simp [grad,commutatorElement_def]
  | drop _ h ih => exact ih.drop (Nat.add_le_add_right h _)

end NilpotentSystems
