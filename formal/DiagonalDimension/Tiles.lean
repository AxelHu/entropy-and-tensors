import DiagonalDimension.ManyCuts
import DiagonalDimension.Carry

/-! One relative system of threshold cuts inside each current cell. -/
noncomputable section
namespace DiagonalDimension
open Finset
open scoped Classical
open PadicOverlap PadicOverlap.Law
open DiagonalOverlap

variable {I Ω K : Type*} [Fintype I] [Fintype Ω]

def Fits (X : Ω → I → ℝ) (k : Ω → K) :=
  ∀ x y, k x = k y → ∀ i, |X x i - X y i| ≤ 1

def tile (X : Ω → I → ℝ) (k : Ω → K) (M : ℕ) (i : I) (x : Ω) :=
  (M:ℝ) * (X x i - X (representative k x) i + 1)

def tests (X : Ω → I → ℝ) (k : Ω → K) (M : ℕ)
    (l : I × Fin (2*M+1)) (x : Ω) := tile X k M l.1 x - l.2.val

def nextKey (X : Ω → I → ℝ) (k : Ω → K) (M : ℕ) (a : ℝ) :=
  representative (finer k (digits (tests X k M) a))

omit [Fintype I] [Fintype Ω] in
lemma tile_bounds (X : Ω → I → ℝ) (k : Ω → K) (M : ℕ) (h : Fits X k) (x : Ω) (i : I) :
    0 ≤ tile X k M i x ∧ tile X k M i x ≤ ((2*M:ℕ):ℝ) := by
  have hh := abs_le.mp (h (representative k x) x
    (Classical.choose_spec (show ∃ y, k y = k x from ⟨x,rfl⟩)) i)
  unfold tile
  push_cast
  constructor
  · exact mul_nonneg (by positivity) (by linarith)
  · rw [mul_comm (2:ℝ)]
    exact mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg M)

lemma slot_detect {x y a : ℝ} {N : ℕ} (ha : a ∈ Set.Icc (0:ℝ) 1)
    (hx : 0 ≤ x ∧ x ≤ N)
    (h : ∀ l : Fin (N+1), decide (x - l.val ≤ a) = decide (y - l.val ≤ a)) :
    y - x ≤ 1 := by
  let j := ⌈x-a⌉₊
  have hj : j ≤ N := Nat.ceil_le.mpr (by linarith [ha.1,hx.2])
  have hp : x - (j:ℝ) ≤ a := by unfold j;linarith [Nat.le_ceil (x-a)]
  have hq : y - (j:ℝ) ≤ a := by
    have he := h ⟨j,Nat.lt_succ_of_le hj⟩
    simpa [hp] using he
  by_cases he : 0 ≤ x-a
  · unfold j at hq
    linarith [Nat.ceil_lt_add_one he]
  · have hz : j = 0 := Nat.ceil_eq_zero.mpr (le_of_not_ge he)
    rw [hz,Nat.cast_zero] at hq
    linarith [hx.1,ha.2]

omit [Fintype I] [Fintype Ω] in
lemma tile_detect (X : Ω → I → ℝ) (k : Ω → K) (M : ℕ) (h : Fits X k)
    {a : ℝ} (ha : a ∈ Set.Icc (0:ℝ) 1) {x y : Ω}
    (he : nextKey X k M a x = nextKey X k M a y) (i : I) :
    (M:ℝ)*|X x i - X y i| ≤ 1 := by
  have ht := Prod.mk.inj ((representative_eq (finer k (digits (tests X k M) a)) x y).mp he)
  have hp : ∀ l : Fin (2*M+1), decide (tile X k M i x - l.val ≤ a) =
      decide (tile X k M i y - l.val ≤ a) := fun l => congrFun ht.2 (i,l)
  have hv := slot_detect ha (tile_bounds X k M h x i) hp
  have hw := slot_detect ha (tile_bounds X k M h y i) (fun l => (hp l).symm)
  have hr := (representative_eq k x y).mpr ht.1
  simp only [tile,hr] at hv hw
  rw [←abs_of_nonneg (Nat.cast_nonneg (α:=ℝ) M),←abs_mul,abs_le]
  constructor <;> linarith

omit [Fintype I] [Fintype Ω] in
lemma tile_total {J : Type*} [Fintype J] (X : Ω → I → ℝ) (k : Ω → K)
    (M : ℕ) {x y : J → Ω} (he : replica J k x = replica J k y)
    (ht : familySum J X x = familySum J X y) (l : I × Fin (2*M+1)) :
    familySum J (tests X k M l) x = familySum J (tests X k M l) y := by
  have hr j := (representative_eq k (x j) (y j)).mpr (congrFun he j)
  have hs := congrFun ht l.1
  simp only [familySum,sum_apply] at hs
  simp only [familySum,tests,tile,hr,sum_sub_distrib,←mul_sum,sum_add_distrib,hs]

end DiagonalDimension
