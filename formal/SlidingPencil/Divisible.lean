import SlidingPencil.Grid

/-! Force divisibility modulo the short inputs. Only the first d layers
of an already shortened quotient are charged to the grid. -/
namespace SlidingPencil
open LayerPacking
open BiasCompression Submodule
noncomputable section
variable {p : ℕ} {X Y Z W : Type*} [AddCommGroup X] [AddCommGroup Y]
  [AddCommGroup Z] [AddCommGroup W]


variable [Finite X]

lemma truncation (A : Submodule ℤ X) (d : ℕ) :
    cod p (A ⊔ LinearMap.range (scale p d)) =
      cod p A - cod p (depth p d A) := by
  have h := rk_ker ⊤ A (scale p d : X →ₗ[ℤ] X)
  rw [rk,Submodule.map_top,vol_top,top_inf_eq] at h
  rw [cod,cod,cod,←sub_div]
  congr 1
  change _ = vol X - vol A - (vol X - vol (A.comap (scale p d)))
  linarith

lemma divisible (hp : p.Prime) (hX : Primary p X) (V : Submodule ℤ X) (d : ℕ) :
    ∃ K : Submodule ℤ X, cod p K ≤ 16*d*cod p V ∧
      ∀ t, t ≤ 16*d^2 → ∀ x ∈ depth p t K,
        ∃ x₀ ∈ depth p (d^2) V, ∃ u : X, p^t • (x-x₀) = p^(t+d) • u := by
  let A := depth p (d^2) V
  let H := A ⊔ LinearMap.range (scale p d)
  obtain ⟨K,_,c,e⟩ := simultaneous_tiles hp hX H (16*d^2)
  refine ⟨K,c.trans ?_,?_⟩
  · have h : cod p H ≤ d*dropP p A := by
      unfold H;rw [truncation];exact (scales A d).2
    have h₁ := mul_le_mul_of_nonneg_left (drop_budget (p:=p) V (d^2))
      (by positivity : (0:ℝ) ≤ 16*d)
    have h₂ := mul_le_mul_of_nonneg_left h (by positivity : (0:ℝ) ≤ 1+((16*d^2:ℕ):ℝ))
    push_cast at h₁ h₂ ⊢
    unfold A at *
    linarith [mul_nonneg (Nat.cast_nonneg (α:=ℝ) d) (drop_nonneg (p:=p) (depth p (d^2) V))]
  intro t ht x hx
  have he := e 0 t ht
  rw [zero_add,tile,depth_zero,zero_add] at he
  obtain ⟨a,ha,b,hb,rfl⟩ := Submodule.mem_sup.mp (he hx)
  obtain ⟨x₀,h₀,z,⟨u,rfl⟩,rfl⟩ := Submodule.mem_sup.mp ha
  refine ⟨x₀,h₀,u,?_⟩
  change p^t • (x₀+p^d • u+b-x₀) = _
  rw [add_assoc,add_sub_cancel_left,smul_add,show p^t • b = 0 from hb,add_zero,pow_add,mul_smul]
end
end SlidingPencil
