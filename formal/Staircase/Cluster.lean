import Staircase.Split

/-! Explicit isolated clusters at every generation. The depth deficit is linear, not just unbounded. -/
open Finset
namespace Staircase
set_option maxHeartbeats 1200000

noncomputable section

def node (n : ℕ) (z : E) := F^[n] (G^[n] (F z))
def outer (n : ℕ) : ℝ := b^n/128
def inner (n : ℕ) : ℝ := (r*b)^n

lemma node_mem (n : ℕ) {z : E} (hz : z ∈ K) : node n z ∈ K :=
  K_left.iterate n (K_right.iterate n (K_left hz))

lemma inner_pos (n : ℕ) : 0 < inner n := pow_pos (mul_pos r_pos b_pos) n
lemma outer_pos (n : ℕ) : 0 < outer n := div_pos (pow_pos b_pos n) (by norm_num)
lemma outer_eq (n : ℕ) : outer n = r^n*((r^n)^2/128) := by
  unfold outer b
  rw [← pow_mul,Nat.mul_comm,pow_mul]
  ring

lemma node_near (n : ℕ) {z w : E} (hz : z ∈ K) (hw : w ∈ K)
    (h : dist (node n z) w < outer n) : ∃ x ∈ K, w = node n x := by
  have hp := pow_pos r_pos n
  have hl := pow_le_one₀ r_pos.le r_lt.le (n:=n)
  have hr : (r^n)^2/128 ≤ 1/4 := by nlinarith
  have hs := lt_of_le_of_lt (components (node n z) w).1 h
  rw [outer_eq] at hs
  have ht : r^n*((r^n)^2/128) ≤ r^n/4 := by
    rw [div_eq_mul_one_div (r^n) 4]
    exact mul_le_mul_of_nonneg_left hr hp.le
  obtain ⟨y,hy,rfl⟩ :=
    F_near n (K_right.iterate n (K_left hz)) hw (hs.trans_le ht)
  unfold node at hs
  rw [F_hor,F_hor,←mul_sub,abs_mul,abs_of_pos hp] at hs
  obtain ⟨x,hx,rfl⟩ := shelf_near n hz hy ((mul_lt_mul_iff_right₀ hp).mp hs)
  exact ⟨x,hx,rfl⟩

lemma node_size (n : ℕ) {z w : E} (hz : z ∈ K) (hw : w ∈ K) :
    dist (node n z) (node n w) ≤ inner n := by
  have p := K_sub (K_left hz)
  have q := K_sub (K_left hw)
  have u : |(F z).1 - (F w).1| ≤ 1 := by
    rw [abs_le]
    constructor <;> linarith [p.1.1,p.1.2,q.1.1,q.1.2]
  have v : |(F z).2 - (F w).2| ≤ 1 := by
    rw [abs_le]
    constructor <;> linarith [p.2.1,p.2.2,q.2.1,q.2.2]
  have hp := pow_pos r_pos n
  have hb := pow_pos b_pos n
  unfold inner node
  rw [Prod.dist_eq,Real.dist_eq,Real.dist_eq,max_le_iff,mul_pow]
  constructor
  · rw [F_hor,F_hor,←mul_sub,shelf_hor n (K_sub hz) (K_sub hw),
        abs_mul,abs_mul,abs_of_pos hp,abs_of_pos hb,←mul_assoc]
    exact mul_le_of_le_one_right (by positivity) u
  · rw [F_vert,G_vert,G_vert,←mul_sub,abs_mul,abs_mul,abs_of_pos hb,abs_of_pos hp,
        ←mul_assoc,mul_comm (b^n)]
    exact mul_le_of_le_one_right (by positivity) v

lemma crater (n : ℕ) : ∃ z ∈ K, ∀ w ∈ K, dist z w < outer n → dist z w ≤ inner n := by
  refine ⟨_,node_mem n K_start,?_⟩
  intro w hw h
  obtain ⟨x,hx,rfl⟩ := node_near n K_start hw h
  exact node_size n K_start hx
end

end Staircase
