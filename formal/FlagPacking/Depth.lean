import NeumannGap.Flow
import Mathlib.Tactic.Linarith

/-! Count layers and retain the excess below each layer's endpoint. -/
namespace FlagPacking
open Finset
variable {G : Type*} [Fintype G]

def zone (a : ℕ) (f : G → ℕ) (i : ℕ) : Finset G := {g | f g ≤ a*i}
def count (a : ℕ) (f : G → ℕ) (i : ℕ) : ℕ := (zone a f i).card
def depth (a : ℕ) (f : G → ℕ) (i : ℕ) : ℕ := ∑ g, (a*i - f g)

@[simp] lemma mem {a i : ℕ} {g : G} {f : G → ℕ} :
    g ∈ zone a f i ↔ f g ≤ a*i := by simp [zone]

lemma account (a i : ℕ) (f : G → ℕ) :
    (∑ g ∈ zone a f i, f g) + depth a f i = a*i*count a f i := by
  have t : depth a f i = ∑ g ∈ zone a f i, (a*i - f g) := by
    symm
    apply sum_subset (subset_univ _)
    intro g _ hg
    exact Nat.sub_eq_zero_of_le (le_of_not_ge (mt mem.mpr hg))
  rw [t,← sum_add_distrib]
  have h : ∀ g ∈ zone a f i, f g + (a*i - f g) = a*i :=
    fun _ hg => Nat.add_sub_of_le (mem.mp hg)
  exact (sum_const_nat h).trans (Nat.mul_comm _ _)

omit [Fintype G] in
private lemma term (a i : ℕ) (f : G → ℕ) (g : G) :
    (a*i - f g) + (if f g ≤ a*i then a else 0) ≤ a*(i+1)-f g := by
  rw [Nat.mul_succ]
  split <;> omega

lemma depth_step (a i : ℕ) (f : G → ℕ) :
    depth a f i + a*count a f i ≤ depth a f (i+1) := by
  have h := sum_le_sum (s := univ) (fun g _ => term a i f g)
  rw [sum_add_distrib,← sum_filter,sum_const,Nat.nsmul_eq_mul,mul_comm _ a] at h
  exact h

lemma depth_strict {a i : ℕ} {f : G → ℕ} {g : G} (lo : a*i < f g)
    (hi : f g < a*(i+1)) :
    depth a f i + a*count a f i < depth a f (i+1) := by
  have h := sum_lt_sum (s := univ) (fun w _ => term a i f w)
    ⟨g,mem_univ _,by rw [if_neg lo.not_ge];omega⟩
  rw [sum_add_distrib,← sum_filter,sum_const,Nat.nsmul_eq_mul,mul_comm _ a] at h
  exact h

lemma depth_integral {a r : ℕ} {f : G → ℕ} (ha : 0 < a)
    (sharp : ∀ i < r, depth a f (i+1) = depth a f i + a*count a f i)
    (g : G) (top : f g ≤ a*r) : a ∣ f g := by
  let i := f g / a
  have le : a*i ≤ f g := Nat.mul_div_le _ _
  rcases le.eq_or_lt with e|lt
  · exact ⟨i,e.symm⟩
  have hi : f g < a*(i+1) := by
    unfold i
    rw [Nat.mul_succ]
    have := Nat.mod_add_div (f g) a
    have := Nat.mod_lt (f g) ha
    omega
  have hr : i < r := Nat.lt_of_mul_lt_mul_left (lt.trans_le top)
  exact False.elim ((depth_strict lt hi).ne (sharp i hr).symm)

lemma transfer {a b c i j : ℕ} {p q F : G → ℕ}
    (hi : i ≤ c) (mass : ∀ g, F g + p g = a*c)
    (transport : b * (∑ g ∈ zone a p i, F g) ≤ c * (∑ h ∈ zone a q j, q h)) :
    b*(a*(c-i)*count a p i + depth a p i) + c*depth a q j ≤ c*a*j*count a q j := by
  have u := account a i p
  have v := account a j q
  have e : (∑ g ∈ zone a p i, F g) + (∑ g ∈ zone a p i, p g) = count a p i * (a*c) := by
    rw [← sum_add_distrib]
    exact sum_const_nat (fun g _ => mass g)
  have w := Nat.sub_add_cancel hi
  have small : a*(c-i)*count a p i + depth a p i = (∑ g ∈ zone a p i, F g) := by
    linarith only [u,e,congrArg (fun t => a*t*count a p i) w]
  rw [small]
  linarith only [transport,congrArg (fun t => c*t) v]

end FlagPacking
