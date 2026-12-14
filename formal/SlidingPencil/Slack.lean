import SlidingPencil.Grid

/-! A single label works at all heights, with a prescribed loss of depth. -/
namespace SlidingPencil
open LayerPacking
open BiasCompression Submodule
noncomputable section
variable {p : ℕ} {X Y Z W : Type*} [AddCommGroup X] [AddCommGroup Y]
  [AddCommGroup Z] [AddCommGroup W]

variable [Finite X]

theorem slack (hp : p.Prime) (hX : Primary p X) (U : Submodule ℤ X) (d : ℕ) :
    ∃ K : Submodule ℤ X, K ≤ U ∧ cod p K ≤ (1+(d:ℝ)) * cod p U ∧
      ∀ t : ℕ, d ≤ t → ∀ x ∈ depth p t K,
        ∃ y ∈ depth p (t-d) U, p^t • x = p^t • y := by
  obtain ⟨K,hK,c,e⟩ := simultaneous_tiles hp hX U d
  refine ⟨K,hK,c,?_⟩
  intro t ht x hx
  obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le' ht
  obtain ⟨y,hy,z,hz,rfl⟩ := Submodule.mem_sup.mp (e i d le_rfl hx)
  rw [Nat.add_sub_cancel]
  exact ⟨y,hy,by rw [smul_add,show p^(i+d) • z = 0 from hz,add_zero]⟩

end
end SlidingPencil
