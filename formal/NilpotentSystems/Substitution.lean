import NilpotentSystems.Scalars
import Mathlib.Tactic.LinearCombination

/-! Binomial substitution and exact division on a previously cut locus. -/
noncomputable section
namespace NilpotentSystems
open Set Filter Subgroup Group
open scoped BigOperators Classical commutatorElement

open PolynomialSpectrum
variable {I J : Type} {S : Set (Input I)} {n m : ℕ} {p q : Input I → ℕ}

lemma Shadow.mul (hp : Shadow S n p) (hq : Shadow S m q) :
    Shadow S (n+m) (fun z => p z * q z) := by
  obtain ⟨D,hd,h⟩ := hp
  obtain ⟨E,he,k⟩ := hq
  refine ⟨D*E,mul_pos hd he,fun M => ?_⟩
  obtain ⟨P,hP,e⟩ := h M
  obtain ⟨Q,hQ,a⟩ := k M
  refine ⟨_,product hP hQ,fun x hx => ?_⟩
  rw [e _ hx,a _ hx]
  push_cast
  ring

lemma Shadow.add (hp : Shadow S n p) (hq : Shadow S n q) :
    Shadow S n (fun z => p z + q z) := by
  obtain ⟨D,hd,h⟩ := hp
  obtain ⟨E,he,k⟩ := hq
  refine ⟨D*E,mul_pos hd he,fun M => ?_⟩
  obtain ⟨P,hP,e⟩ := h M
  obtain ⟨Q,hQ,a⟩ := k M
  have h₁ := product hP (poly_const (X:=Grid M I) 0 (E : ZMod M))
  have h₂ := product hQ (poly_const (X:=Grid M I) 0 (D : ZMod M))
  refine ⟨_,h₁.add h₂,fun x hx => ?_⟩
  rw [e _ hx,a _ hx]
  push_cast
  ring

lemma choose_step (M x k : ℕ) :
    ((x : ZMod M)-k) * (x.choose k) = ↑(k+1) * (x.choose (k+1)) := by
  have h := congrArg (fun t : ℕ => (t : ZMod M)) (Nat.add_one_mul_choose_eq x k)
  rw [Nat.choose_succ_succ x k] at h
  push_cast at h ⊢
  linear_combination h

lemma Shadow.binom (hp : Shadow S n p) (k : ℕ) :
    Shadow S (k*n) (fun z => (p z).choose k) := by
  induction k with
  | zero => simpa using (Shadow.const (S:=S) 0 1)
  | succ k ih =>
    obtain ⟨D,hd,h⟩ := hp
    obtain ⟨E,he,f⟩ := ih
    refine ⟨D*E*(k+1),by positivity,fun M => ?_⟩
    obtain ⟨P,hP,e⟩ := h M
    obtain ⟨Q,hQ,a⟩ := f M
    rw [Nat.succ_mul]
    refine ⟨_,product hQ (hP.sub (poly_const n ((D*k:ℕ):ZMod M))),fun x hx => ?_⟩
    rw [e _ hx,a _ hx]
    push_cast
    have hh := choose_step M (p x) k
    push_cast at hh
    linear_combination (D:ZMod M)*E * hh

lemma Shadow.div (hp : Shadow S n p) (hm : 0 < m) :
    Shadow {z | z ∈ S ∧ m ∣ p z} n (fun z => p z / m) := by
  obtain ⟨D,hd,h⟩ := hp
  refine ⟨D*m,mul_pos hd hm,fun M => ?_⟩
  obtain ⟨P,hP,e⟩ := h M
  refine ⟨P,hP,fun x hx => ?_⟩
  rw [e _ hx.1,mul_assoc,Nat.mul_div_cancel' hx.2]

lemma Token.subst {w : J → ℕ} {f : Input J → ℕ} (hf : Token w n f)
    {z : Input I → Input J} (hz : ∀ i, Shadow S (w i) (fun x => z x i)) :
    Shadow S n (fun x => f (z x)) := by
  induction hf with
  | const c => exact Shadow.const 0 c
  | binom i k => exact (hz i).binom k
  | add _ _ h k => exact h.add k
  | mul _ _ h k => exact h.mul k
  | raise _ h k => exact k.raise h

end NilpotentSystems
