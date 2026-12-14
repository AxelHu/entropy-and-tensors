import LocalDecoder.Cost

/-! Opposite staircases. The quotient lengths form an arithmetic
progression and the tested distances are powers of four. -/
namespace LocalDecoder
open Finset
noncomputable section
variable {n p : ℕ}

def width (n : ℕ) : ℕ := 4^n
def unit (n : ℕ) := width n * width n
def size (n r : ℕ) := 2*unit n + 2*width n*r
def step (i : Fin n) : ℕ := 4^i.val
def rise (i : Fin n) := width n * step i
def fall (i : Fin n) : ℕ := 4^(n-1-i.val)

lemma width_pos (n : ℕ) : 0 < width n := by unfold width;positivity
lemma step_pos (i : Fin n) : 0 < step i := by unfold step;positivity
lemma fall_pos (i : Fin n) : 0 < fall i := by unfold fall;positivity

lemma rise_min (i : Fin n) : width n ≤ rise i := by
  exact Nat.le_mul_of_pos_right _ (step_pos i)

lemma step_max (i : Fin n) : step i ≤ width n :=
  Nat.pow_le_pow_right (by decide) i.isLt.le

lemma rise_max (i : Fin n) : rise i ≤ unit n :=
  Nat.mul_le_mul_left _ (step_max i)

lemma fall_max (i : Fin n) : 4*fall i ≤ width n := by
  unfold fall width;rw [mul_comm,←pow_succ]
  exact Nat.pow_le_pow_right (by decide) (by omega)

lemma rise_step {i j : Fin n} (h : i < j) : 4*rise i ≤ rise j := by
  unfold rise step;rw [mul_left_comm, mul_comm 4,←pow_succ]
  exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) h)

lemma fall_step {i j : Fin n} (h : i < j) : 4*fall j ≤ fall i := by
  unfold fall;rw [mul_comm,←pow_succ]
  exact Nat.pow_le_pow_right (by decide) (by omega)

lemma edge_size (i : Fin n) (r : ℕ) : size n (r+step i) = size n r + 2*rise i := by
  unfold size rise;ring

lemma size_min (n r : ℕ) : 2*unit n ≤ size n r := Nat.le_add_right _ _

lemma size_max {r : ℕ} (h : r < 2*width n) : size n r ≤ 6*unit n := by
  unfold size unit
  nlinarith [Nat.mul_le_mul_left (width n) h.le]

def right (n r : ℕ) [NeZero n] : Code (Fin n) where
  B := size n r
  A i := fall i - 1
  N i := size n r + 2*rise i + fall i + 1
  period i := by omega
  onto := by
    refine ⟨⟨n-1,by have := NeZero.pos n;omega⟩,?_⟩
    simp [fall]

def left (n r : ℕ) [NeZero n] : Code (Fin n) where
  B := size n r
  A i := rise i - width n
  N i := size n r + 2*fall i - (rise i - width n)
  period i := by omega
  onto := by
    refine ⟨⟨0,NeZero.pos n⟩,?_⟩
    simp [rise, step]

variable [NeZero n]

lemma right_period (i : Fin n) (r : ℕ) :
    (right n r).N i + (right n r).A i = size n r + 2*rise i + 2*fall i := by
  simp only [right];have := fall_pos i; omega

lemma left_period (i : Fin n) (r : ℕ) :
    (left n r).N i + (left n r).A i = size n r + 2*fall i := by
  simp only [left];have := rise_max i;have := size_min n r; omega

omit [NeZero n] in
lemma rise_sep {i j : Fin n} (h : i < j) : 2*rise i + 2*fall i < rise j := by
  have := rise_step h;have := rise_min i;have := fall_max i;have := fall_pos i;omega

omit [NeZero n] in
lemma fall_sep {i j : Fin n} (h : i < j) : 2*fall j < fall i := by
  have := fall_step h;have := fall_pos j;omega

def ascending (n r : ℕ) [NeZero n] : Stair (right n r) (unit n) where
  test i := size n r + rise i
  price i := fall i
  large i := by have := size_min n r;omega
  bounded i := by rw [right_period];omega
  seen i := by simp only [right];have := fall_pos i;omega
  separate i j h e := by
    rw [right_period]
    rcases h.lt_or_gt with z|z
    · have := rise_sep z;omega
    · have := rise_sep z;omega
  decrease i j h := by
    simp only [right]
    rcases le_or_gt i j with e|e
    · rcases e.eq_or_lt with rfl|z
      · exact le_rfl
      · have := fall_step z;omega
    · have := rise_sep e;omega

def descending (n r : ℕ) [NeZero n] : Stair (left n r) (unit n) where
  test i := size n r - rise i
  price i := rise i + fall i
  large i := by have := size_min n r;have := rise_max i;omega
  bounded i := by rw [left_period];have := size_min n r;have := rise_max i;omega
  seen i := by simp only [left];have := fall_pos i;omega
  separate i j h e := by
    rw [left_period]
    have := size_min n r;have := rise_max i;have := rise_max j
    rcases h.lt_or_gt with z|z
    · have := fall_sep z;omega
    · have := fall_sep z;omega
  decrease i j h := by
    simp only [left]
    have := size_min n r;have := rise_max i;have := rise_max j
    rcases le_or_gt j i with e|e
    · rcases e.eq_or_lt with rfl|z
      · exact le_rfl
      · have := rise_step z;omega
    · have := fall_sep e;omega

end
end LocalDecoder
