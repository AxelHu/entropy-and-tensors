import BinaryHyperplanes.Transposition

/-! A hyperplane discrepancy preserves the diagonal second moment. -/
open Finset
namespace BinaryHyperplanes
set_option maxHeartbeats 1200000

open Module
variable {W : Type*} [AddCommGroup W] [Module K W]
  [Fintype (Dual K W)]
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
  {w : ι → ι → W}

def defects (w : ι → ι → W) (e : W) : Finset (Dual K W) :=
  univ.filter fun c => (pencil w c).det = c e

theorem mem_defects {e : W} {c : Dual K W} :
    c ∈ defects w e ↔ (pencil w c).det = c e := by simp [defects]

theorem indicators (a b t u : K) :
    (if u = t then (1+a)*(1+b) else 0) =
      (1+a)*(1+b)*u + (1+a)*(1+b)*(1+t) := by
  revert a b t u
  decide

theorem bitsum (a b : K) :
    a*b = (1+a)*(1+b)+(1+a)*(1+a)+(1+b)*(1+b)+1 :=
  (by decide : ∀ a b : K, a*b = (1+a)*(1+b)+(1+a)*(1+a)+(1+b)*(1+b)+1) a b

theorem gram (symm : ∀ i j, w i j = w j i) (dim : finrank K W = Fintype.card ι + 1)
    (big : 4 ≤ finrank K W)
    (z : Dual K W) (nz : z ≠ 0)
    (diag : ∀ i, z (w i i) = 0)
    (uniq : ∀ c : Dual K W, (∀ i, c (w i i) = 0) → c = 0 ∨ c = z)
    (onto : ∀ a : ι → K, ∃ c : Dual K W, ∀ i, c (w i i) = a i)
    (e : W) (even : (∑ _c ∈ defects w e, (1 : K)) = 0) (i j : ι) :
    (∑ c ∈ defects w e, c (w i i) * c (w j j)) = z (w i j) := by
  classical
  have g (a b : ι) : (∑ c ∈ defects w e, (1+c (w a a))*(1+c (w b b))) = z (w a b) := by
    rw [defects,sum_filter]
    simp_rw [indicators]
    rw [sum_add_distrib,moment symm dim z nz diag uniq onto]
    suffices h : ∑ c : Dual K W, (1+c (w a a))*(1+c (w b b))*(1+c e) = 0 by
      rw [h,add_zero]
    apply parity {w a a,w b b,e}
    · have h₁ := card_insert_le (w a a) ({w b b,e} : Finset W)
      have h₂ := card_insert_le (w b b) ({e} : Finset W)
      rw [card_singleton] at h₂
      omega
    · intro c d h
      rw [h (w a a) (by simp),h (w b b) (by simp),h e (by simp)]
  calc (∑ c ∈ defects w e, c (w i i)*c (w j j)) =
      ∑ c ∈ defects w e, ((1+c (w i i))*(1+c (w j j))+
        (1+c (w i i))*(1+c (w i i))+(1+c (w j j))*(1+c (w j j))+1) :=
        sum_congr rfl (fun _ _ => bitsum _ _)
    _ = _ := by rw [sum_add_distrib,sum_add_distrib,sum_add_distrib,g,g,g,diag,diag,even]
                simp only [add_zero]
end BinaryHyperplanes
