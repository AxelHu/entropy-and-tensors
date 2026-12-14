import SliceDescent.Radicals

/-! Contract a parity-cube slice. A weighted sum of its coordinates
is multiplication of the corresponding radical expansions. -/
namespace SliceDescent
open Finset Module
noncomputable section
variable {K L : Type*} [Field K] [Field L] [Algebra K L]
    {I : Type*} [DecidableEq I] [Fintype I]

abbrev Chart (I K : Type*) := Finset I → K

def flatten (t : I → K) (x y z : Chart I K) :=
  ∑ A, ∑ B, rad t (A ∪ B) * (x A * y B * z (symmDiff A B))

lemma flattened (t : I → K) (x y z : Chart I K) :
    form (cube t) ![x,y,z] = flatten t x y z := by
  rw [form,sum_triple]
  simp only [cube,Fin.prod_univ_three,Matrix.cons_val_zero,Matrix.cons_val_one,
    Matrix.cons_val_two,ite_mul,zero_mul]
  simp [flatten]

def flat (t : I → K) (x : Chart I K) : Chart I K →ₗ[K] Dual K (Chart I K) where
  toFun y :=
    { toFun := flatten t x y
      map_add' := by intro u v; simp [flatten,mul_add,sum_add_distrib]
      map_smul' := by
        intro c z
        dsimp [flatten]
        simp only [mul_sum]
        exact sum_congr rfl fun A _ => sum_congr rfl fun B _ => by ring }
  map_add' := by
    intro y u; apply LinearMap.ext; intro z
    change flatten t x (y+u) z = flatten t x y z + flatten t x u z
    simp [flatten,mul_add,add_mul,sum_add_distrib]
  map_smul' := by
    intro c y; apply LinearMap.ext; intro z
    change flatten t x (c • y) z = c * flatten t x y z
    simp only [flatten,Pi.smul_apply,smul_eq_mul,mul_sum]
    exact sum_congr rfl fun A _ => sum_congr rfl fun B _ => by ring

def pack (s : I → L) (x : Chart I K) := ∑ A, rad s A * algebraMap K L (x A)

variable {s : I → L} {t : I → K}

lemma contraction (h : ∀ i, algebraMap K L (t i) = (s i)^2)
    (hs : ∀ A, rad s A ≠ 0) (x y : Chart I K) :
    ∑ C, algebraMap K L (flatten t x y (Pi.single C 1)) * (rad s C)⁻¹ =
      pack s x * pack s y := by
  unfold flatten pack
  conv_lhs => simp only [map_sum,sum_mul]
  rw [sum_comm,sum_mul_sum]
  apply sum_congr rfl
  intro A _
  rw [sum_comm]
  apply sum_congr rfl
  intro B _
  rw [Fintype.sum_eq_single (symmDiff A B)]
  · rw [Pi.single_eq_same,mul_one,map_mul,map_mul,squared h,join_square]
    calc
      _ = rad s A * algebraMap K L (x A) * (rad s B * algebraMap K L (y B)) *
        (rad s (symmDiff A B) * (rad s (symmDiff A B))⁻¹) := by ring
      _ = _ := by rw [mul_inv_cancel₀ (hs _),mul_one]
  · intro C hc
    rw [Pi.single_eq_of_ne hc.symm,mul_zero,mul_zero,map_zero,zero_mul]

end
end SliceDescent
