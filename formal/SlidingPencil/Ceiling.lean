import LayerPacking.Paths

/-! Pay for a list of evenly spaced ceilings instead of individual heights. -/
namespace SlidingPencil
open LayerPacking
open BiasCompression Submodule
noncomputable section
variable {p : ℕ} {X Y Z W : Type*} [AddCommGroup X] [AddCommGroup Y]
  [AddCommGroup Z] [AddCommGroup W]


variable [Finite X]

lemma ceiling_grid (hp : p.Prime) (U : Submodule ℤ X) (m d n : ℕ)
    (h : n*d ≤ 16*(m+1)) :
    ∃ K : Submodule ℤ X, cod p K ≤ n*17*cod p U ∧
      ∀ t, t < n*d → ∀ x ∈ depth p t K,
        ∃ x₀ ∈ depth p m U, p^(t+d) • (x-x₀) = 0 := by
  induction n with
  | zero => exact ⟨⊤,by simp,by simp⟩
  | succ n ih =>
    let u := (n+1)*d
    let A := depth p m U
    let H := A.map (p^u • LinearMap.id : X →ₗ[ℤ] X)
    have ha : A ≤ depth p u H := fun x hx => ⟨x,hx,rfl⟩
    have h' : (u:ℝ) ≤ 16*((m:ℝ)+1) := by exact_mod_cast h
    obtain ⟨K,e,c⟩ := cut_budget hp H U ha (by norm_num) h'
    rw [Nat.succ_mul] at h ⊢
    obtain ⟨L,hL,f⟩ := ih (by omega)
    refine ⟨L ⊓ K,?_,?_⟩
    · push_cast;linarith [cod_inf (p:=p) L K]
    intro t ht x hx
    by_cases l : t < n*d
    · exact f _ l x (mem_depth.mp hx).1
    have hu : t ≤ u := by unfold u;rw [Nat.succ_mul];omega
    have hu' : u ≤ t+d := by unfold u;rw [Nat.succ_mul];omega
    obtain ⟨a,ha,e'⟩ := (mem_depth.mp (e (depth_incr K hu (mem_depth.mp hx).2)) : p^u • x ∈ H)
    refine ⟨a,ha,?_⟩
    have hc : x-a ∈ depth p u (⊥ : Submodule ℤ X) := by
      rw [mem_depth,Submodule.mem_bot,smul_sub,sub_eq_zero]
      exact e'.symm
    exact depth_incr _ hu' hc

lemma bounded (hp : p.Prime) (U : Submodule ℤ X) (d : ℕ) :
    ∃ K : Submodule ℤ X, cod p K ≤ 272*d*cod p U ∧
      ∀ t, t < 16*d^2 → ∀ x ∈ depth p t K,
        ∃ x₀ ∈ depth p (d^2) U, p^(t+d) • (x-x₀) = 0 := by
  have h := ceiling_grid hp U (d^2) d (16*d) (by rw [mul_assoc,←sq];omega)
  rw [mul_assoc (16:ℕ),←sq] at h
  obtain ⟨K,c,e⟩ := h
  exact ⟨K,by push_cast at c;linarith,e⟩
end
end SlidingPencil
