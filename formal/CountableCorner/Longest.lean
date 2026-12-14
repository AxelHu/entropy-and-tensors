import CountableCorner.Germ

/-! Longest cyclics in a single germ are relatively divisible. -/
namespace CountableCorner
open Submodule Finset
noncomputable section
universe u
variable {R : Type u} [CommRing R] {e : R}

open LayerCriterion
variable {A : Type u} [AddCommGroup A] [Module R A] {m : Ideal R} {p : R}

namespace Axis
variable (h : Axis m p) (q : thin m A)
include h q

lemma longest {y : A} (hy : y ≠ 0) :
    ∃ n : ℕ, (∀ w : A, p^(n+1) • w = 0) ∧ ∃ x : A, p^n • x ≠ 0 := by
  classical
  obtain ⟨a,u,t,g⟩ := kill_pow h.powers h.prime h.small
  have some : ∃ n : ℕ, ∀ x : A, p^n • x = 0 := ⟨t,q _ ⟨a,u.1,g⟩⟩
  let k := Nat.find some
  have kx : ∀ x : A, p^k • x = 0 := Nat.find_spec some
  have nz : k ≠ 0 := fun e => hy (by simpa [e] using kx y)
  obtain ⟨n,hn⟩ := Nat.exists_eq_succ_of_ne_zero nz
  have e : ¬ ∀ w : A, p^n • w = 0 := Nat.find_min some (by change n < k;omega)
  push Not at e
  exact ⟨n,by rw [hn] at kx;exact kx,e⟩

lemma ann {n : ℕ} {x : A} (g : p^n • x ≠ 0) {r : R} (k : r • x = 0) :
    Div m (p^(n+1)) r := by
  apply (h.either r n).resolve_right
  intro l
  obtain ⟨a,ha⟩ := q.scalar h.powers h.prime l
  exact g (by rw [ha,smul_comm,k,smul_zero])

lemma rel {n : ℕ} {x : A} (g : p^n • x ≠ 0) (k : ∀ w : A, p^(n+1) • w = 0)
    (r s : R) (w : A) (eq : r • w = s • x) : ∃ t : R, s • x = r • t • x := by
  by_cases l : Div m r s
  · obtain ⟨a,ha⟩ := q.scalar h.powers h.prime l
    exact ⟨a,ha x⟩
  obtain ⟨b,hb,e,u,v⟩ := h.small_factor l
  obtain ⟨a,ha⟩ := q.scalar h.powers h.prime (h.covers b hb)
  have z : p^n • (x-b • w) ≠ 0 := by
    rw [smul_sub,ha,←mul_smul,←pow_succ,k,sub_zero];exact g
  have n : s • (x-b • w) = 0 := by
    rw [smul_sub,←mul_smul,←v,mul_smul,eq,q.off u,sub_self]
  obtain ⟨d,hd⟩ := q.scalar h.powers h.prime (h.ann q z n)
  exact ⟨0,by rw [hd,k,zero_smul,smul_zero]⟩

end Axis
end
end CountableCorner
