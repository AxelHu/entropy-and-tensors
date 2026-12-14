import CyclicCovers.Product
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Tactic.Positivity
import Mathlib.Algebra.Order.BigOperators.Ring.Finset

/-! The diagonal factorial form and adjointness of the raising / lowering
operators on parallel slices. All coefficients and weights are integral. -/
namespace CyclicCovers
open Finset
variable {I : Type*} [Fintype I] [DecidableEq I]

def factorial (n : ℤ) : ℤ := n.toNat.factorial

lemma fact_pos (n : ℤ) : 0 < factorial n := by
  unfold factorial
  exact_mod_cast Nat.factorial_pos _

lemma fact_step {n : ℤ} (h : 0 ≤ n) : factorial (n+1) = (n+1)*factorial n := by
  unfold factorial
  rw [Int.toNat_add h (by decide : (0:ℤ) ≤ 1),show (1:ℤ).toNat = 1 from rfl,Nat.factorial_succ]
  push_cast
  rw [Int.toNat_of_nonneg h]

def rho (l a : Vec I) := ∏ i, factorial (a i) * factorial (l i - a i)

omit [DecidableEq I] in
lemma rho_pos (l a : Vec I) : 0 < rho l a :=
  prod_pos (fun _ _ => mul_pos (fact_pos _) (fact_pos _))

lemma rho_step {l a : Vec I} {j : I} (ha : 0 ≤ a j) (hb : a j < l j) :
    (l j - a j)*rho l (a+dir j) = (a j + 1)*rho l a := by
  let p (b : Vec I) (k : I) := factorial (b k) * factorial (l k - b k)
  have e : ∏ k ∈ univ.erase j, p (a+dir j) k = ∏ k ∈ univ.erase j, p a k := by
    apply prod_congr rfl
    intro k hk
    simp only [p,Pi.add_apply,dir_ne (Ne.symm (mem_erase.mp hk).1),add_zero]
  unfold rho
  rw [← mul_prod_erase _ (p (a+dir j)) (mem_univ j),
      ← mul_prod_erase _ (p a) (mem_univ j),e,
      ← mul_assoc (l j - a j),← mul_assoc (a j + 1)]
  congr 1
  have he : factorial (l j - a j) = (l j - a j) * factorial (l j - (a j+1)) := by
    simpa only [show l j - (a j+1)+1 = l j - a j by ring]
      using fact_step (by omega : 0 ≤ l j - (a j+1))
  simp only [p,Pi.add_apply,dir_eq,fact_step ha,he]
  ring

omit [Fintype I] [DecidableEq I] in
lemma translate {A B : Finset (Vec I)} {f g : Vec I → ℤ} (u : Vec I)
    (hf : ∀ a ∈ A, f a ≠ 0 → a+u ∈ B)
    (hg : ∀ b ∈ B, g b ≠ 0 → b-u ∈ A)
    (he : ∀ a ∈ A, a+u ∈ B → f a = g (a+u)) :
    ∑ a ∈ A, f a = ∑ b ∈ B, g b := by
  rw [← sum_filter_ne_zero A,← sum_filter_ne_zero B]
  apply sum_bij' (fun a _ => a+u) (fun b _ => b-u)
  · intro a h
    obtain ⟨ha,hna⟩ := mem_filter.mp h
    have hb := hf _ ha hna
    exact mem_filter.mpr ⟨hb,(he _ ha hb) ▸ hna⟩
  · intro b h
    obtain ⟨hb,hnb⟩ := mem_filter.mp h
    have ha := hg _ hb hnb
    refine mem_filter.mpr ⟨ha,?_⟩
    rw [he _ ha (by rwa [sub_add_cancel]),sub_add_cancel]
    exact hnb
  · exact fun _ _ => add_sub_cancel_right ..
  · exact fun _ _ => sub_add_cancel ..
  · intro a h
    obtain ⟨ha,hna⟩ := mem_filter.mp h
    exact he _ ha (hf _ ha hna)

def slice (l : Vec I) (i : I) (k : ℤ) := (box l).filter fun a => a i = k

lemma slice_iff {l a : Vec I} {i : I} {k : ℤ} :
    a ∈ slice l i k ↔ a ∈ box l ∧ a i = k := mem_filter

lemma slice_up {l a : Vec I} {i : I} {k : ℤ} (ha : a ∈ slice l i k)
    (h : k < l i) : a+dir i ∈ slice l i (k+1) := by
  obtain ⟨h₁,h₂⟩ := slice_iff.mp ha
  refine slice_iff.mpr ⟨box_iff.mpr ?_,by rw [Pi.add_apply,dir_eq,h₂]⟩
  intro j
  have := box_iff.mp h₁ j
  rw [Pi.add_apply]
  by_cases he : i = j
  · subst j; rw [dir_eq]; omega
  rw [dir_ne he,add_zero]; assumption

lemma slice_down {l a : Vec I} {i : I} {k : ℤ} (ha : a ∈ slice l i (k+1))
    (h : 0 ≤ k) : a-dir i ∈ slice l i k := by
  obtain ⟨h₁,h₂⟩ := slice_iff.mp ha
  refine slice_iff.mpr ⟨box_iff.mpr ?_,by rw [Pi.sub_apply,dir_eq,h₂]; omega⟩
  intro j
  have := box_iff.mp h₁ j
  rw [Pi.sub_apply]
  by_cases he : i = j
  · subst j; rw [dir_eq]; omega
  rw [dir_ne he,sub_zero]; assumption

end CyclicCovers
