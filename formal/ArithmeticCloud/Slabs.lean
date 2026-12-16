import ArithmeticCloud.Geometry
import ArithmeticCloud.Subpower
import Mathlib.Data.Int.Interval
import Mathlib.Data.Nat.Sqrt

/-! Two-coordinate windows on the integer norm ellipsoid. -/
open Finset
namespace ArithmeticCloud
set_option maxHeartbeats 1200000


namespace Q

def tag : Bool → Q → ℤ × ℤ
  | false,p => (h₂ p,h₃ p)
  | true,p => (h₂ p,h₁ p)

def unused : Bool → Q → ℤ × ℤ
  | false,p => (h₀ p,h₁ p)
  | true,p => (h₀ p,h₃ p)

def weight : Bool → ℕ
  | false => 3
  | true => 15

def offset : Bool → ℤ × ℤ → ℤ
  | false,x => 5*x.1^2 + 15*x.2^2
  | true,x => 5*x.1^2 + 3*x.2^2

theorem split_norm (b : Bool) (p : Q) :
    Binary.form (weight b) (unused b p) + offset b (tag b p) = 36*N p := by
  rw [← ellipsoid]
  cases b <;> simp [Binary.form, weight, unused, offset, tag] <;> ring

theorem tag_fibre {n : ℕ} {M : ℤ} (hM : M ≤ (4:ℤ)^n)
    (b : Bool) (x : ℤ × ℤ) (P : Finset Q)
    (hp : ∀ p ∈ P, N p = M) (ht : ∀ p ∈ P, tag b p = x) :
    P.card ≤ Binary.cost n := by
  let L := 36*M - offset b x
  have ho : 0 ≤ offset b x := by
    cases b <;> dsimp [offset] <;> nlinarith [sq_nonneg x.1, sq_nonneg x.2]
  have hl : L.toNat ≤ 36*4^n := by
    have h' : L ≤ ((36*4^n:ℕ):ℤ) := by
      push_cast
      unfold L; linarith
    omega
  have hi : Set.InjOn (unused b) P := by
    intro p h q k e
    have w := (ht p h).trans (ht q k).symm
    cases b <;> simp only [unused,tag,Prod.mk.injEq] at e w
    · exact coords_inj e.1 e.2 w.1 w.2
    · exact coords_inj e.1 w.2 w.1 e.2
  rw [← card_image_of_injOn hi]
  apply Binary.bounded_fibre (by cases b <;> decide : 1 < weight b)
    (by cases b <;> decide) hl
  intro y hy
  obtain ⟨p,hp',rfl⟩ := mem_image.mp hy
  have e := split_norm b p
  rw [ht p hp', hp p hp'] at e
  have := Binary.form_nonneg (weight b) (unused b p)
  unfold L
  omega

def rail (x : ℤ) (R : ℕ) : Finset ℤ := Icc (x-R) (x+R)

theorem card_rail (x : ℤ) (R : ℕ) : (rail x R).card = 2*R+1 := by
  rw [rail,Int.card_Icc]; omega

theorem in_rail {u x : ℤ} {r B : ℕ} (hr : 0 < r) (h : (u-x)^2*(r:ℤ) ≤ B) :
    u ∈ rail x (B/r).sqrt := by
  have a : (u-x).natAbs^2*r ≤ B := by
    have h' : (((u-x).natAbs^2*r:ℕ):ℤ) ≤ B := by
      rw [Nat.cast_mul,Nat.cast_pow,Int.natAbs_sq]
      exact h
    exact_mod_cast h'
  have b : (u-x).natAbs ≤ (B/r).sqrt :=
    Nat.le_sqrt.mpr ((Nat.le_div_iff_mul_le hr).mpr (by simpa only [sq] using a))
  rw [rail,mem_Icc]
  omega

theorem area_budget {r : ℕ} (hr : 0 < r) (B : ℕ) :
    (2*(B/r).sqrt+1)^2*r ≤ 8*B + 2*r := by
  let R := (B/r).sqrt
  have e : R*R*r ≤ B := (Nat.le_div_iff_mul_le hr).mp (Nat.le_sqrt.mp le_rfl)
  have u : (2*R+1)^2 ≤ 8*(R*R)+2 := by
    have h : R ≤ R*R := Nat.le_mul_self R
    nlinarith
  exact (Nat.mul_le_mul_right r u).trans (by nlinarith)

theorem slab {n r B : ℕ} {M : ℤ} (hr : 0 < r) (hM : M ≤ (4:ℤ)^n)
    (b : Bool) (x : ℤ × ℤ) (P : Finset Q) (hp : ∀ p ∈ P, N p = M)
    (ht : ∀ p ∈ P, ((tag b p).1-x.1)^2*(r:ℤ) ≤ B ∧ ((tag b p).2-x.2)^2*(r:ℤ) ≤ B) :
    P.card*r ≤ Binary.cost n * (8*B+2*r) := by
  let R := (B/r).sqrt
  have hm : ∀ p ∈ P, tag b p ∈ rail x.1 R ×ˢ rail x.2 R :=
    fun p h => mem_product.mpr ⟨in_rail hr (ht p h).1,in_rail hr (ht p h).2⟩
  have hf : ∀ y ∈ rail x.1 R ×ˢ rail x.2 R,
      (P.filter fun p => tag b p = y).card ≤ Binary.cost n :=
    fun y _ => tag_fibre hM b y _ (fun p h => hp p (mem_filter.mp h).1)
      (fun _ h => (mem_filter.mp h).2)
  have he := card_le_mul_card_image_of_maps_to hm (Binary.cost n) hf
  rw [card_product,card_rail,card_rail,← sq] at he
  exact (Nat.mul_le_mul_right r he).trans (by
    rw [mul_assoc]; exact Nat.mul_le_mul_left _ (area_budget hr B))

end Q

end ArithmeticCloud
