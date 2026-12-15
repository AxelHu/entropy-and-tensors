import NilpotentSystems.Diagonal

/-! Below twice the minimum, every higher-degree equation descends to the two smallest primes. -/
noncomputable section
namespace NilpotentSystems
open Set Filter Subgroup Group
open scoped BigOperators Classical commutatorElement

open PolynomialSpectrum

variable {X A : Type} [AddCommGroup X] [AddCommGroup A] [Fintype X]
  {P : X → A} {d : ℕ}

def Six (P : X → A) := (∀ x, (6:ℕ) • P x = 0) ∧ ∀ h x, P (x+(6:ℕ) • h) = P x

lemma lift_six (hm : 1/2 < mass P) (h : ∀ k, Six (diff P k)) : Six P := by
  constructor
  · intro x
    obtain ⟨y,hy,_⟩ := adjacent hm 0
    simpa [diff,hy] using (h (x-y)).1 y
  · intro t x
    obtain ⟨y,hy,hz⟩ := adjacent hm ((6:ℕ) • t)
    have he := (h (x-y)).2 t y
    rw [diff,diff,add_right_comm,hz,hy,add_sub_cancel,sub_zero,sub_zero] at he
    exact he

lemma quadratic_six (hp : Poly 2 P) (hm : 1/2 < mass P) : Six P := by
  apply lift_six hm
  intro h
  obtain ⟨x,hx,hx'⟩ := adjacent hm h
  have he (y : X) : (6:ℕ) • diff P h y = 0 := by
    simpa [diff,hx,hx'] using six_mixed hp hm h (y-x) x
  obtain ⟨φ,hφ⟩ := affine_of_poly (poly_succ.mp hp h)
  refine ⟨he,?_⟩
  intro k z
  have h₀ := he k
  rw [hφ,smul_add,he 0,add_zero] at h₀
  rw [hφ (z+_),map_add,map_nsmul,h₀,add_zero,hφ z]

theorem sparse_six (hp : Poly (d+2) P) (hs : 1-mass P < (1/2:ℝ)^(d+1)) : Six P := by
  induction d generalizing P with
  | zero =>
    apply quadratic_six hp
    rw [pow_one] at hs
    linarith
  | succ d ih =>
    have hu := pow_le_one₀ (by norm_num : 0 ≤ (1/2:ℝ)) (by norm_num) (n:=d+1)
    rw [pow_succ] at hs
    apply lift_six (by linarith)
    intro h
    exact ih (poly_succ.mp hp h) ((support_budget P h).trans_lt (by linarith))

#print axioms sparse_six

end NilpotentSystems
