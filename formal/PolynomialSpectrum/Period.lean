import PolynomialSpectrum.Affine

/-! Periods of bounded-degree maps and a bound for their differences. -/
noncomputable section
namespace PolynomialSpectrum
open BiasSpectrum Set Filter Topology
open scoped BigOperators Classical Ordinal


variable {A X : Type} [AddCommGroup X] [AddCommGroup A]
  {P : X → A} {d : ℕ}

def periods (P : X → A) : AddSubgroup X where
  carrier := {h | ∀ x, P (x+h) = P x}
  zero_mem' := by intro x;rw [add_zero]
  add_mem' := by intro h k hh hk x;rw [←add_assoc,hk,hh]
  neg_mem' := by
    intro h hh x
    simpa using (hh (x+-h)).symm

lemma Poly.scale (hp : Poly d P) (k : ℕ) : Poly d (fun x => k • P x) :=
  hp.map (packHom (fun a => k • a) (fun _ _ => smul_add _ _ _))

lemma Periodic.kills (hp : Poly d P) {k : ℕ} (hs : ∀ x, k • x ∈ periods P) :
    ∀ x y, k^d • P x = k^d • P y := by
  induction d generalizing P with
  | zero =>
    rw [Poly] at hp
    intro x y
    rw [hp x y]
  | succ d ih =>
    let Q (x : X) := k^d • P x
    have hs' (h x : X) : k • x ∈ periods (diff P h) := by
      intro y
      rw [diff,add_right_comm,hs x,hs x,diff]
    have hq : Poly 1 Q := by
      apply poly_succ.mpr
      intro h
      rw [Poly]
      intro x y
      simpa only [diff,Q,smul_sub] using ih (poly_succ.mp hp h) (hs' h) x y
    obtain ⟨φ,hφ⟩ := affine_of_poly hq
    have hz (x : X) : k • φ x = 0 := by
      have he : Q (k • x) = Q 0 := congrArg (fun a => k^d • a)
        (show P (k • x) = P 0 by simpa using hs x 0)
      rw [hφ (k • x),map_nsmul] at he
      exact add_right_cancel (he.trans (zero_add _).symm)
    intro x y
    rw [pow_succ',mul_smul,mul_smul]
    change k • Q x = k • Q y
    rw [hφ x,hφ y,smul_add,smul_add,hz,hz]

def mass [Fintype X] (P : X → A) : ℝ := 𝔼 x, if P x = 0 then 1 else 0

variable [Fintype X]

omit [AddCommGroup X] in
lemma mass_hit (h : 0 < mass P) : ∃ x, P x = 0 := by
  by_contra! he
  simp [mass,he] at h

lemma mass_le (P : X → A) : mass P ≤ 1 :=
  Finset.expect_le Finset.univ_nonempty (fun _ _ => by split <;> norm_num)

lemma mass_diff (P : X → A) : (mass P)^2 ≤ 𝔼 h, mass (diff P h) := by
  let v (x : X) := if P x = 0 then (1:ℝ) else 0
  have he (x : X) : (𝔼 h, v (x+h)) = mass P :=
    Fintype.expect_equiv (Equiv.addLeft x) _ _ fun _ => rfl
  have h : (𝔼 h, 𝔼 x, v x * v (x+h)) = (mass P)^2 := by
    rw [Finset.expect_comm]
    simp only [←Finset.mul_expect,he,←Finset.expect_mul]
    exact (sq _).symm
  rw [←h]
  apply Finset.expect_le_expect
  intro t _
  apply Finset.expect_le_expect
  intro x _
  simp only [v,diff]
  split_ifs <;> norm_num
  grind

end PolynomialSpectrum
