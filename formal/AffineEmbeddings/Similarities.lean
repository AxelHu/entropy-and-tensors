import AdditiveGrowth
import Mathlib.Analysis.Normed.Operator.LinearIsometry
import Mathlib.Analysis.Normed.Operator.Bilinear
import Mathlib.Tactic.Module

/-! Similarities and left-to-right word notation. No inner product is used. -/

noncomputable section
namespace AffineEmbeddings
open Finset
open scoped Classical

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Positive scaling, a surjective linear isometry, and a translation. -/
structure Sim (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] where
  r : ℝ
  pos : 0 < r
  U : E ≃ₗᵢ[ℝ] E
  b : E

variable {A : Type*}

namespace Sim

def act (p : Sim E) (x : E) : E := p.b + p.r • p.U x

def back (p : Sim E) (x : E) : E := p.r⁻¹ • p.U.symm (x - p.b)

lemma ne (p : Sim E) : p.r ≠ 0 := p.pos.ne'

@[simp] lemma back_act (p : Sim E) (x : E) : p.back (p.act x) = x := by
  simp [back, act, inv_smul_smul₀ p.ne]

@[simp] lemma act_back (p : Sim E) (x : E) : p.act (p.back x) = x := by
  simp [back, act, smul_inv_smul₀ p.ne]

lemma act_sub (p : Sim E) (x y : E) : p.act x - p.act y = p.r • p.U (x-y) := by
  rw [map_sub, smul_sub, act, act]
  abel

lemma back_sub (p : Sim E) (x y : E) :
    p.back x - p.back y = p.r⁻¹ • p.U.symm (x-y) := by
  rw [back, back, ← smul_sub, ← map_sub, sub_sub_sub_cancel_right]

lemma dist_act (p : Sim E) (x y : E) : dist (p.act x) (p.act y) = p.r * dist x y := by
  rw [dist_eq_norm, act_sub, norm_smul, Real.norm_of_nonneg p.pos.le,
    LinearIsometryEquiv.norm_map, dist_eq_norm]

lemma dist_back (p : Sim E) (x y : E) :
    dist (p.back x) (p.back y) = p.r⁻¹ * dist x y := by
  rw [dist_eq_norm, back_sub, norm_smul, Real.norm_of_nonneg (inv_pos.mpr p.pos).le,
    LinearIsometryEquiv.norm_map, dist_eq_norm]

@[fun_prop] lemma continuous_act (p : Sim E) : Continuous p.act := by
  unfold act
  fun_prop

@[fun_prop] lemma continuous_back (p : Sim E) : Continuous p.back := by
  unfold back
  fun_prop

lemma inj (p : Sim E) : Function.Injective p.act :=
  Function.LeftInverse.injective p.back_act

def unit (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] : Sim E :=
  ⟨1, one_pos, 1, 0⟩

def chain (p q : Sim E) : Sim E :=
  ⟨p.r * q.r, mul_pos p.pos q.pos, q.U.trans p.U, p.act q.b⟩

@[simp] lemma unit_r : (unit E).r = 1 := rfl

@[simp] lemma unit_back (x : E) : (unit E).back x = x := by simp [unit,back]; rfl

@[simp] lemma unit_act (x : E) : (unit E).act x = x := by simp [unit,act]

@[simp] lemma act_chain (p q : Sim E) (x : E) : (p.chain q).act x = p.act (q.act x) := by
  change p.act q.b + (p.r * q.r) • p.U (q.U x) = _
  simp [act, smul_add, mul_smul, add_assoc]

@[simp] lemma back_chain (p q : Sim E) (x : E) :
    (p.chain q).back x = q.back (p.back x) := by
  apply (p.chain q).inj
  rw [act_back, act_chain, act_back, act_back]

end Sim

def word (φ : A → Sim E) : List A → Sim E
  | [] => Sim.unit E
  | a::w => (φ a).chain (word φ w)

variable (φ : A → Sim E)

@[simp] lemma word_nil : word φ [] = Sim.unit E := rfl

@[simp] lemma word_r_nil : (word φ []).r = 1 := rfl

@[simp] lemma word_r_cons (a : A) (w : List A) :
    (word φ (a::w)).r = (φ a).r * (word φ w).r := rfl

@[simp] lemma word_act_cons (a : A) (w : List A) (x : E) :
    (word φ (a::w)).act x = (φ a).act ((word φ w).act x) :=
  (φ a).act_chain (word φ w) x

lemma word_r_cat (u v : List A) :
    (word φ (u++v)).r = (word φ u).r * (word φ v).r := by
  induction u with
  | nil => simp
  | cons a u ih => simp only [List.cons_append, word_r_cons, ih, mul_assoc]

lemma word_act_cat (u v : List A) (x : E) :
    (word φ (u++v)).act x = (word φ u).act ((word φ v).act x) := by
  induction u with
  | nil => simp
  | cons a u ih => simp only [List.cons_append, word_act_cons, ih]

lemma word_back_cat (u v : List A) (x : E) :
    (word φ (u++v)).back x = (word φ v).back ((word φ u).back x) := by
  apply (word φ (u++v)).inj
  rw [Sim.act_back, word_act_cat, Sim.act_back, Sim.act_back]

lemma word_U_cat (u v : List A) (x : E) :
    (word φ (u++v)).U x = (word φ u).U ((word φ v).U x) := by
  induction u with
  | nil => rfl
  | cons a u ih => exact congrArg (φ a).U ih

lemma word_homogeneous {α : ℝ} (h : ∀ a, (φ a).r = α) (u : List A) :
    (word φ u).r = α ^ u.length := by
  induction u with
  | nil => simp
  | cons a u ih => simp [h, ih, pow_succ']

lemma word_maps {X : Set E} (hx : ∀ a, Set.MapsTo (φ a).act X X) (u : List A) :
    Set.MapsTo (word φ u).act X X := by
  intro x hm
  induction u with
  | nil => simpa using hm
  | cons a u ih => rw [word_act_cons]; exact hx a ih

end AffineEmbeddings
