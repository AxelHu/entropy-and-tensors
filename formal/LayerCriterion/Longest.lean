import LayerCriterion.Parameter

/-! In any nonzero module, choose a cyclic submodule of maximal length
on one nonzero component. -/
namespace LayerCriterion
open Submodule Chase
noncomputable section
variable {R : Type*} [CommRing R] {m : Ideal R}
variable {M : Type*} [AddCommGroup M] [Module R M]

lemma pick (d : Stops R) {y : M} (hy : y ≠ 0) :
    ∃ n : Ideal R, n.IsMaximal ∧ ∃ c : Component n, c.e • y ≠ 0 := by
  let J : Ideal R := (LinearMap.toSpanSingleton R M y).ker
  have j : J ≠ ⊤ := fun k => hy (by
    have t : (1 : R) • y = 0 := (J.eq_top_iff_one.mp k)
    simpa using t)
  obtain ⟨n,hn,le⟩ := Ideal.exists_le_maximal J j
  obtain ⟨c⟩ := component d hn.isPrime
  exact ⟨n,hn,c,fun z => c.outside (le z)⟩

namespace Component
variable {c : Component m} {p : R} {n : ℕ}

lemma longest (hm : m.IsPrime) (d : Stops R) (hp : p ∈ m)
    {y : M} (hy : c.e • y ≠ 0) :
    ∃ n : ℕ, (∀ w : M, p^(n+1) • c.e • w = 0) ∧
      ∃ x : M, c.e • x = x ∧ p^n • x ≠ 0 := by
  classical
  have all : ∃ k : ℕ, ∀ w : M, p^k • c.e • w = 0 := by
    obtain ⟨k,hk⟩ := c.nil hm d hp
    exact ⟨k,fun w => by rw [←mul_smul,mul_comm,hk,zero_smul]⟩
  let k := Nat.find all
  have hk : ∀ w : M, p^k • c.e • w = 0 := Nat.find_spec all
  have nz : k ≠ 0 := fun e => hy (by simpa [e] using hk y)
  obtain ⟨n,hn⟩ := Nat.exists_eq_succ_of_ne_zero nz
  have e : ¬ ∀ w : M, p^n • c.e • w = 0 := Nat.find_min all (by change n < k;omega)
  push Not at e
  obtain ⟨w,hw⟩ := e
  exact ⟨n,by rw [hn] at hk; exact hk,c.e • w,by rw [←mul_smul,c.idem],hw⟩

lemma top_order (gp : ∀ r ∈ m, p ∣ c.e*r) {x : M}
    (ex : c.e • x = x) (px : p^n • x ≠ 0) (r : R) (z : r • x = 0) :
    p^(n+1) ∣ c.e*r := by
  by_contra e
  obtain ⟨v,hv⟩ := c.compare_power _ gp n r e
  apply px
  calc
    p^n • x = (c.e*p^n) • x := by rw [mul_comm,mul_smul,ex]
    _ = 0 := by rw [hv,mul_comm,mul_smul,z,smul_zero]

lemma killed (h : ∀ w : M, p^(n+1) • c.e • w = 0) {x : M}
    (ex : c.e • x = x) (r : R) (z : p^(n+1) ∣ c.e*r) : r • x = 0 := by
  obtain ⟨v,hv⟩ := z
  have t := h x
  rw [ex] at t
  calc
    r • x = (c.e*r) • x := by rw [mul_comm,mul_smul,ex]
    _ = 0 := by rw [hv,mul_comm,mul_smul,t,smul_zero]

end Component

end
end LayerCriterion
