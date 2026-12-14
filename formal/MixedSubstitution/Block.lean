import MixedSubstitution.Heights

/-! Iterate all the fine steps of one coarse block. -/
namespace MixedSubstitution
open LayerPacking
open BiasCompression Submodule
noncomputable section
variable {p : ℕ} {X Y Z W : Type*} [AddCommGroup X] [AddCommGroup Y]
  [AddCommGroup Z] [AddCommGroup W]

variable [Finite X]

lemma block (hp : p.Prime) {H K : Submodule ℤ X} (hk : K ≤ H)
    {n : ℕ} (hn : ∀ x : X, p^n • x ∈ K) (a b w v k : ℕ)
    (ha : a ≤ b) (h : k*v ≤ b) :
    ∃ D : Submodule ℤ X,
      w * cod p D ≤ ((b:ℝ)+n) * (w * dropP p K + k * (cod p (profile p H K a) -
        cod p (profile p H K b))) ∧
      (H ⊓ depth p b D ≤ profile p H K b) ∧
      ∀ t, b-k*v ≤ t → t < b → H ⊓ depth p t D ≤
        profile p H K (t+v) ⊔ depth p w (profile p H K a) := by
  induction k with
  | zero =>
    obtain ⟨D,hD,e⟩ := block_top hp hk hn b
    refine ⟨D,?_,hD,?_⟩
    · simp only [Nat.cast_zero,zero_mul,add_zero]
      rw [mul_left_comm (↑b + ↑n : ℝ)]
      exact mul_le_mul_of_nonneg_left e (by positivity)
    intro t ht ht'; omega
  | succ k ih =>
    -- The cut at b must remain in force on every smaller interval.
    obtain ⟨D,cD,hD,eD⟩ := ih (by rw [Nat.succ_mul] at h;omega)
    let u := b-k*v
    have hu : u ≤ b := Nat.sub_le _ _
    obtain ⟨L,eL,cL⟩ := fine_step hp hk hn ha hu w
    refine ⟨D ⊓ L,?_,(inf_le_inf_left H (depth_mono inf_le_left b)).trans hD,?_⟩
    · have hx := mul_le_mul_of_nonneg_left (cod_inf (p:=p) D L) (Nat.cast_nonneg (α:=ℝ) w)
      have hy := mul_le_mul_of_nonneg_right
        (add_le_add_left (show (u:ℝ) ≤ b by exact_mod_cast hu) (n:ℝ))
        (sub_nonneg.mpr (cod_anti (p:=p) (profile_mono (p:=p) (H:=H) (K:=K) ha)))
      push_cast
      linarith
    intro t ht ht' x hx
    by_cases ht₀ : u ≤ t
    · exact eD t ht₀ ht' ⟨hx.1,(mem_depth.mp hx.2).1⟩
    have ht₁ : t ≤ u := by omega
    have ht₂ : u ≤ t+v := by unfold u;rw [Nat.succ_mul] at ht h;omega
    apply (eL.trans (sup_le_sup_right (profile_mono ht₂) _))
    exact ⟨hD ⟨hx.1,depth_incr D ht'.le (mem_depth.mp hx.2).1⟩,
      depth_incr L ht₁ (mem_depth.mp hx.2).2⟩

end
end MixedSubstitution
