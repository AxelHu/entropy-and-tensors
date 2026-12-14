import FourCopies.Silence

/-! Stationary-phase equality on an unramified square modulus.
This version keeps the multiplier and the ambient ring abstract. -/
namespace WireMoments
open Finset FourCopies
variable {G X : Type*} [CommRing G] [AddCommGroup X] [Fintype X]

def quiet (q : X → G) (shift : X →+ X) (x : X) :=
  ∀ u, diff q x (shift u)=0

theorem average (q : X → G) (χ : AddChar G ℂ) (h : Quad q)
    (shift : X →+ X) (zero : ∀ u, q (shift u)=0)
    (x : X) (loud : ¬ quiet q shift x)
    (full : ∀ g, χ g=1 ↔ g=0) :
    ∑ u, χ (q (x+shift u))=0 := by
  classical
  let ψ : AddChar X ℂ := ⟨fun u => χ (diff q x (shift u)),
    by simp [zero_diff h],
    by intro y z; dsimp; rw [map_add,h x,AddChar.map_add_eq_mul]⟩
  have ne : ψ≠0 := by
    intro nz
    apply loud
    intro u
    exact (full _).mp (AddChar.eq_zero_iff.mp nz u)
  have r : ∑ u, ψ u = 0 := by rw [AddChar.sum_eq_ite,if_neg ne]
  simp only [expand q χ x,zero,AddChar.map_zero_eq_one,mul_one,← mul_sum]
  exact (congrArg (χ (q x)*·) r).trans (mul_zero _)

theorem stationary (q : X → G) (h : Quad q)
    (shift : X →+ X) (zero : ∀ u, q (shift u)=0)
    (fixed : ∀ x, quiet q shift x → q x=0)
    (χ ψ : AddChar G ℂ) (full : ∀ g, χ g=1 ↔ g=0) (also : ∀ g, ψ g=1 ↔ g=0) :
    freq q χ = freq q ψ := by
  have roll (a : AddChar G ℂ) :
      (Fintype.card X : ℂ)*freq q a = ∑ x, ∑ u, a (q (x + shift u)) := by
    have e (u : X) : (∑ x, a (q (x+shift u)))=freq q a :=
      Equiv.sum_comp (Equiv.addRight (shift u)) (fun x => a (q x))
    rw [sum_comm]
    simp only [e,sum_const,card_univ,nsmul_eq_mul]
  apply mul_left_cancel₀ (Nat.cast_ne_zero.mpr (Fintype.card_ne_zero (α:=X)) :
      (Fintype.card X : ℂ)≠0)
  rw [roll,roll]
  apply sum_congr rfl
  intro x _
  by_cases v : quiet q shift x
  · have f (u : X) : q (x+shift u)=0 := by
      have d := v u
      simpa only [diff,fixed x v,zero,sub_zero] using d
    simp only [f,AddChar.map_zero_eq_one]
  · rw [average q χ h shift zero x v full,average q ψ h shift zero x v also]

end WireMoments
