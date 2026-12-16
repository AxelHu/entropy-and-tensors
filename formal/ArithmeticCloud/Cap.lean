import ArithmeticCloud.Observable
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Nat.Choose.Central
import Mathlib.Data.List.OfFn
import Mathlib.Data.Fintype.Basic

/-! Both small-ball counts on the same sample, with one uniform subpower constant. -/
open Finset
namespace ArithmeticCloud
set_option maxHeartbeats 1200000


open Q

def closeAxis (S : Finset (List Bool)) (n r B : ℕ) :=
  (S ×ˢ S).filter fun p => axisTest p.1 p.2 * r ≤ (B:ℤ)*36^n

def closeAngle (S : Finset (List Bool)) (n r B : ℕ) :=
  (S ×ˢ S).filter fun p => angleTest p.1 p.2 * r ≤ 120*(B:ℤ)*36^n

theorem sample_bound {S : Finset (List Bool)} {n : ℕ} (hS : ∀ w ∈ S, w.length = n)
    (r B : ℕ) (hr : 0 < r) :
    ((closeAxis S n r B).card+(closeAngle S n r B).card)*r ≤
      8064*Binary.cost n*(r*2^n+B*4^n) := by
  let f : List Bool × List Bool → Q × Q := fun p => (val p.1,val p.2)
  have hi : Function.Injective f := fun _ _ e =>
    Prod.ext (val_injective (Prod.mk.inj e).1) (val_injective (Prod.mk.inj e).2)
  have h : ∀ p ∈ S ×ˢ S, val p.1 ∈ words n ∧ val p.2 ∈ words n := by
    intro p hp
    obtain ⟨ha,hb⟩ := mem_product.mp hp
    exact ⟨words_iff.mpr ⟨p.1,hS _ ha,rfl⟩,words_iff.mpr ⟨p.2,hS _ hb,rfl⟩⟩
  have ha : (closeAxis S n r B).card ≤ (pairs n r (36*B)).card := by
    apply card_le_card_of_injOn f _ hi.injOn
    intro p hp
    obtain ⟨hp,he⟩ := mem_filter.mp hp
    obtain ⟨hx,hy⟩ := mem_product.mp hp
    exact mem_filter.mpr ⟨mem_product.mpr (h _ hp), (axis_num (hS _ hx) (hS _ hy)).mp he⟩
  have hb : (closeAngle S n r B).card ≤ (angPairs n r (36*B)).card := by
    apply card_le_card_of_injOn f _ hi.injOn
    intro p hp
    obtain ⟨hp,he⟩ := mem_filter.mp hp
    obtain ⟨hx,hy⟩ := mem_product.mp hp
    exact mem_filter.mpr ⟨mem_product.mpr (h _ hp), (angle_num (hS _ hx) (hS _ hy)).mp he⟩
  have a := (Nat.mul_le_mul_right r ha).trans (axis_bound _ _ _ hr)
  have b := (Nat.mul_le_mul_right r hb).trans (angle_bound _ _ _ hr)
  rw [add_mul]
  linarith [Nat.zero_le (Binary.cost n * r * 2^n)]

def fromSet {n : ℕ} (s : Finset (Fin n)) := List.ofFn fun i => decide (i ∈ s)

def balanced (n : ℕ) :=
  ((univ : Finset (Fin n)).powersetCard (n/2)).image fromSet

theorem balanced_len (n : ℕ) : ∀ w ∈ balanced n, w.length = n := by
  intro w hw
  obtain ⟨p,_,rfl⟩ := mem_image.mp hw
  simp [fromSet]

theorem balanced_card (n : ℕ) : (balanced n).card = n.choose (n/2) := by
  have h : Function.Injective (fromSet (n:=n)) := by
    intro s t e
    unfold fromSet at e
    have hx := List.ofFn_injective e
    ext i
    simpa using congrFun hx i
  rw [balanced,card_image_of_injective _ h,card_powersetCard]
  simp

theorem balanced_lower (k : ℕ) (hk : 4 ≤ k) :
    2^(2*k) ≤ k*(balanced (2*k)).card := by
  rw [balanced_card,Nat.mul_div_cancel_left _ (by decide : 0 < 2),pow_mul]
  exact (Nat.four_pow_lt_mul_centralBinom _ hk).le

/-- One integer price works for all radii simultaneously. Raising this price to
any fixed positive integer power costs at most a constant times 16^n. -/
theorem uniform_price :
    ∃ c : ℕ → ℕ, (∀ k : ℕ, 0 < k → ∃ K : ℕ, ∀ n : ℕ, (c n)^k ≤ K * 16^n) ∧
      ∀ (n r B : ℕ), 0 < r → ∀ S : Finset (List Bool), (∀ w ∈ S, w.length = n) →
        ((closeAxis S n r B).card+(closeAngle S n r B).card)*r ≤
          c n*(r*2^n+B*4^n) := by
  refine ⟨fun n => 8064*Binary.cost n,?_,fun _ r B hr S hs => sample_bound hs r B hr⟩
  intro k hk
  refine ⟨8064^k * (61^k * (Binary.overhead k * 36)^2),?_⟩
  intro n
  rw [mul_pow,mul_assoc (8064^k)]
  exact Nat.mul_le_mul_left _ (Binary.cost_budget hk n)

end ArithmeticCloud
