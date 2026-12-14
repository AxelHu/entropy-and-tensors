import SlidingPencil.Energy

/-! Sum the two parts of each price along opposite axes. -/
namespace SlidingPencil
open LayerPacking
open BiasCompression Submodule
noncomputable section
variable {p : ℕ} {X Y Z W : Type*} [AddCommGroup X] [AddCommGroup Y]
  [AddCommGroup Z] [AddCommGroup W]

lemma parts (a : ℕ → ℝ) (n : ℕ) :
    ∑ i ∈ Finset.range n, ((i:ℝ)+1)*(a i-a (i+1)) =
      (∑ i ∈ Finset.range n, a i) - n*a n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ,Finset.sum_range_succ a,ih,Nat.cast_succ];ring

variable [Finite X] {j : ℕ}

lemma row (U : Submodule ℤ X) (R d : ℕ) (h : 0 < j) :
    ∑ i ∈ Finset.range R, (i:ℝ)*fee p U d i j ≤
      ∑ i ∈ Finset.range R, insideFee p U i j := by
  cases R with
  | zero => simp
  | succ R =>
    rw [Finset.sum_range_succ',Finset.sum_range_succ (fun i => insideFee p U i j)]
    simp only [Nat.cast_zero,zero_mul,add_zero,Nat.cast_succ]
    let a := fun i => insideFee p U i j
    apply le_trans (Finset.sum_le_sum (g:=fun i : ℕ => ((i:ℝ)+1)*(a i-a (i+1)))
      fun i _ => mul_le_mul_of_nonneg_left (horizontal U h) (by positivity))
    rw [parts]
    exact (sub_le_self _ (mul_nonneg (Nat.cast_nonneg _) (inside_nonneg U R j))).trans
      (le_add_of_nonneg_right (inside_nonneg U R j))

lemma col (U : Submodule ℤ X) (d i : ℕ) :
    ∑ j ∈ Finset.range d, ((j:ℝ)+1)*fee p U d i (j+1) ≤
      ∑ j ∈ Finset.range d, outsideFee p U i (j+1) := by
  cases d with
  | zero => simp
  | succ d =>
    rw [Finset.sum_range_succ,Finset.sum_range_succ (fun j => outsideFee p U i (j+1))]
    let a := fun j => outsideFee p U i (j+1)
    have h : (∑ j ∈ Finset.range d, ((j:ℝ)+1)*fee p U (d+1) i (j+1)) ≤
        (∑ j ∈ Finset.range d, a j) - d*a d := by
      rw [← parts]
      exact Finset.sum_le_sum fun j hj => mul_le_mul_of_nonneg_left
        (vertical U (Nat.succ_pos j) (Nat.succ_lt_succ (Finset.mem_range.mp hj))) (by positivity)
    have h' := mul_le_mul_of_nonneg_left (last_row (p:=p) (i:=i) (d:=d+1) U (Nat.succ_pos d))
      (by positivity : 0 ≤ (d:ℝ)+1)
    unfold a at h;linarith

def amount (p : ℕ) (U : Submodule ℤ X) (d : ℕ) (a : ℕ × ℕ) :=
  ((a.1+(a.2+1):ℕ):ℝ) * fee p U d a.1 (a.2+1)

lemma full_cost (U : Submodule ℤ X) (R d : ℕ) :
    ∑ a ∈ (Finset.range R ×ˢ Finset.range d), amount p U d a ≤ d * cod p U := by
  rw [Finset.sum_product]
  simp only [amount,Nat.cast_add,Nat.cast_one,add_mul,Finset.sum_add_distrib]
  let I := Finset.range R
  let J := Finset.range d
  have h₁ := Finset.sum_le_sum (s:=J) (fun j _ => row (p:=p) U R d (Nat.succ_pos j))
  have h₂ := Finset.sum_le_sum (s:=I) (fun i _ => col (p:=p) U d i)
  rw [Finset.sum_comm,Finset.sum_comm (s:=J) (t:=Finset.range R)
    (f:=fun j i => insideFee p U i (j+1))] at h₁
  simp only [add_mul,Finset.sum_add_distrib] at h₂
  apply le_trans (add_le_add h₁ h₂)
  rw [←Finset.sum_add_distrib]
  simp only [J,←Finset.sum_add_distrib,insideFee,outsideFee,sub_add_sub_cancel]
  rw [Finset.sum_comm]
  simp only [Finset.sum_range_sub',Finset.sum_const,Finset.card_range,nsmul_eq_mul,depth_zero]
  exact mul_le_mul_of_nonneg_left (sub_le_self _ (cod_nonneg _)) (Nat.cast_nonneg _)

end
end SlidingPencil
