import NilpotentSystems.Layer

/-! Products, inverses and commutators of weighted variable powers. -/
noncomputable section
namespace NilpotentSystems
open Set Filter Subgroup Group
open scoped BigOperators Classical commutatorElement

variable {J L G : Type} [Group G]

inductive Expr (w : J → ℕ) : ℕ → (Input J → G) → Prop
  | one (n : ℕ) : Expr w n 1
  | letter {n d : ℕ} {a : G} {p} : a ∈ layer G (d+n) → Token w n p →
      Expr w d (fun z => a ^ p z)
  | mul {n : ℕ} {f g} : Expr w n f → Expr w n g → Expr w n (f*g)
  | inv {n : ℕ} {f} : Expr w n f → Expr w n f⁻¹
  | bracket {n m : ℕ} {f g} : Expr w n f → Expr w m g → Expr w (n+m) ⁅f,g⁆
  | drop {n m : ℕ} {f} : Expr w n f → m ≤ n → Expr w m f

namespace Expr
variable {w : J → ℕ} {v : L → ℕ} {n m : ℕ} {f g : Input J → G}

lemma constant (w : J → ℕ) (a : G) : Expr w 0 (fun _ => a) := by
  simpa using (letter (w:=w) (d:=0) (a:=a) (mem_top _) (Token.const 1))

lemma at_zero (hf : Expr w n f) : Expr w 0 f := hf.drop (Nat.zero_le _)

lemma power {p : Input J → ℕ} {a : G} (ha : a ∈ layer G n) (hp : Token w n p) :
    Expr w 0 (fun z => a ^ p z) :=
  letter (by simpa using ha) hp

lemma point (hf : Expr w n f) (x : Input J) : f x ∈ layer G n := by
  induction hf with
  | one n => exact one_mem _
  | letter ha hp => exact (layer _ _).pow_mem (layer_anti (Nat.le_add_right _ _) ha) _
  | mul _ _ h k => exact mul_mem h k
  | inv _ h => exact inv_mem h
  | bracket _ _ h k => exact layer_bracket _ _ _ (commutator_mem_commutator h k)
  | drop _ e h => exact layer_anti e h

lemma conjugate (hf : Expr w n f) (hg : Expr w m g) : Expr w m (f*g*f⁻¹) := by
  have he : f*g*f⁻¹ = ⁅f,g⁆ * g := by simp [commutatorElement_def]
  rw [he]
  exact ((hf.bracket hg).drop (Nat.le_add_left _ _)).mul hg

lemma rename (hf : Expr w n f) (e : J → L) (h : ∀ i, v (e i) = w i) :
    Expr v n (fun z => f (z ∘ e)) := by
  induction hf with
  | one n => exact one _
  | letter ha hp => exact letter ha (hp.rename e h)
  | mul _ _ a b => exact a.mul b
  | inv _ a => exact a.inv
  | bracket _ _ a b => exact a.bracket b
  | drop _ hmn a => exact a.drop hmn

end Expr

end NilpotentSystems
