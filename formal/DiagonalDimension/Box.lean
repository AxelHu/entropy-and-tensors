import DiagonalDimension.Support
import Mathlib.Algebra.Order.Floor.Ring

/-! Rectangular coding and conditional capacities on integer boxes. -/
noncomputable section
namespace DiagonalDimension
open Finset
open scoped Classical
open PadicOverlap PadicOverlap.Law
open DiagonalOverlap

variable {I Ω Γ K : Type*} [Fintype I] [Fintype Ω] [Fintype Γ]

def tag (x : I → ℝ) : I → ℤ := fun i => ⌊x i⌋

def grid (s x : I → ℝ) : I → ℤ := tag (x / s)

def tags (X : Ω → I → ℝ) (x : Ω) := tag (X x)

def box (lo : I → ℤ) (n : I → ℕ) : Finset (I → ℤ) :=
  univ.image (fun u : (i : I) → Fin (n i) => fun i => lo i + (u i).val)

lemma box_card (lo : I → ℤ) (n : I → ℕ) :
    ((box lo n).card : ℝ) ≤ ∏ i, (n i:ℝ) := by
  have h := (card_image_le (s := univ)
    (f := fun u : (i : I) → Fin (n i) => fun i => lo i + (u i).val))
  simp only [card_univ,Fintype.card_pi,Fintype.card_fin] at h
  simpa only [Nat.cast_prod] using (Nat.cast_le (α := ℝ)).mpr h

lemma in_box (lo z : I → ℤ) (n : I → ℕ)
    (h : ∀ i, lo i ≤ z i ∧ z i < lo i + n i) : z ∈ box lo n := by
  let u (i : I) : Fin (n i) := ⟨(z i - lo i).toNat, by have ht := h i; omega⟩
  refine mem_image.mpr ⟨u,mem_univ _,?_⟩
  funext i
  change lo i + ((z i - lo i).toNat : ℤ) = z i
  rw [Int.toNat_of_nonneg (sub_nonneg.mpr (h i).1)]
  ring

lemma floor_near {x y : ℝ} {n : ℕ} (h : x - y ≤ n) : ⌊x⌋ ≤ ⌊y⌋ + n := by
  rw [←Int.lt_add_one_iff,Int.floor_lt]
  push_cast
  linarith [Int.lt_floor_add_one y]

lemma box_close {x y : I → ℝ} {n : ℕ} (h : ∀ i, |x i - y i| ≤ n) :
    tag x ∈ box (fun i => tag y i - n) (fun _ => 2*n+1) := by
  apply in_box
  intro i
  have ha := floor_near (abs_le.mp (h i)).2
  have hb := floor_near (x:=y i) (y:=x i) (n:=n) (by linarith [(abs_le.mp (h i)).1])
  unfold tag
  omega

def fee (I : Type*) [Fintype I] (n : ℕ) :=
  (Fintype.card I : ℝ) * Real.log (n:ℝ)

lemma box_fee (μ : Law Ω) (k : Ω → K) (f : Ω → I → ℤ) {n : ℕ} (hn : 0 < n)
    (h : ∀ x, 0 < μ.p x → ∃ lo, ∀ y, 0 < μ.p y → k y = k x →
      f y ∈ box lo (fun _ => n)) : CE μ k f ≤ fee I n := by
  unfold fee
  rw [←Real.log_pow]
  refine CE_cover _ _ _ (by positivity) fun x hx => ?_
  obtain ⟨lo,hl⟩ := h x hx
  exact ⟨_,by simpa using box_card lo (fun _ => n),hl⟩

lemma close_fee (μ : Law Ω) (k : Ω → K) (f : Ω → I → ℝ) {n : ℕ}
    (h : ∀ x y, 0 < μ.p x → 0 < μ.p y → k y = k x → ∀ i, |f y i - f x i| ≤ n) :
    CE μ k (tags f) ≤ fee I (2*n+1) := by
  refine box_fee μ k (tags f) (by omega) fun x hx => ?_
  exact ⟨_,fun y hy e => box_close (h x y hx hy e)⟩

end DiagonalDimension
