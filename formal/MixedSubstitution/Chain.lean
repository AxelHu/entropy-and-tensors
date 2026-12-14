import MixedSubstitution.Block
import MixedSubstitution.WindowCost

/-! One cut over a whole sequence of coarse blocks. -/
namespace MixedSubstitution
open LayerPacking
open BiasCompression Submodule
noncomputable section
variable {p : ℕ} {X Y Z W : Type*} [AddCommGroup X] [AddCommGroup Y]
  [AddCommGroup Z] [AddCommGroup W]

variable [Finite X]

lemma chain (hp : p.Prime) {H K : Submodule ℤ X} (hk : K ≤ H)
    {n : ℕ} (hn : ∀ x : X, p^n • x ∈ K) (w v k d r N : ℕ)
    (hw : k*v = w) (hr : r*w+n ≤ N) :
    ∃ D : Submodule ℤ X,
      w * cod p D ≤ N * (r * w * dropP p K +
        k * history (fun i => cod p (profile p H K (i*w))) r (d+1)) ∧
      ∀ t, t < r*w → H ⊓ depth p t D ≤
        profile p H K (t+v) ⊔ depth p w (profile p H K (t-d*w)) := by
  let f := fun i => cod p (profile p H K (i*w))
  have hf : Antitone f :=
    fun _ _ h => cod_anti (profile_mono (Nat.mul_le_mul_right w h))
  induction r with
  | zero =>
    refine ⟨⊤,?_,by simp⟩
    simp only [cod_top,mul_zero,Nat.cast_zero,zero_mul,zero_add]
    exact mul_nonneg (Nat.cast_nonneg _) (mul_nonneg (Nat.cast_nonneg _) (history_pos hf _ _))
  | succ r ih =>
    obtain ⟨D,cD,eD⟩ := ih (by rw [Nat.succ_mul] at hr;omega)
    let b := (r+1)*w
    let a := (r-d)*w
    have ha : a ≤ b := Nat.mul_le_mul_right w (by omega)
    obtain ⟨L,cL,_,eL⟩ := block hp hk hn a b w v k ha
      (by rw [hw];unfold b;rw [Nat.succ_mul];omega)
    refine ⟨D ⊓ L,?_,?_⟩
    · have h₁ : (b:ℝ)+n ≤ N := by exact_mod_cast hr
      have h₂ : 0 ≤ w * dropP p K + k * (cod p (profile p H K a) -
          cod p (profile p H K b)) :=
        add_nonneg (mul_nonneg (Nat.cast_nonneg _) (drop_nonneg K))
          (mul_nonneg (Nat.cast_nonneg _) (sub_nonneg.mpr (cod_anti (profile_mono ha))))
      have h₃ := cL.trans (mul_le_mul_of_nonneg_right h₁ h₂)
      have h₄ := mul_le_mul_of_nonneg_left (cod_inf (p:=p) D L) (Nat.cast_nonneg (α:=ℝ) w)
      rw [history_step,Nat.cast_succ]
      dsimp only [a,b] at h₃
      linarith
    intro t ht x hx
    by_cases ht' : t < r*w
    · exact eD t ht' ⟨hx.1,(mem_depth.mp hx.2).1⟩
    have h₁ : b-k*v ≤ t := by unfold b;rw [hw,Nat.succ_mul];omega
    have h₂ : a ≤ t-d*w := by unfold a;rw [Nat.sub_mul];omega
    apply (eL t h₁ ht).trans (sup_le_sup_left (depth_mono (profile_mono h₂) w) _)
    exact ⟨hx.1,(mem_depth.mp hx.2).2⟩

lemma chain_cost (hp : p.Prime) {H K : Submodule ℤ X} (hk : K ≤ H)
    {n : ℕ} (hn : ∀ x : X, p^n • x ∈ K) (w v k d r N : ℕ)
    (hw : k*v = w) (hr : r*w+n ≤ N) :
    ∃ D : Submodule ℤ X,
      w * cod p D ≤ N * (r * w * dropP p K + k * ((d:ℝ)+1) * cod p K) ∧
      ∀ t, t < r*w → H ⊓ depth p t D ≤
        profile p H K (t+v) ⊔ depth p w (profile p H K (t-d*w)) := by
  obtain ⟨D,c,e⟩ := chain hp hk hn w v k d r N hw hr
  refine ⟨D,c.trans ?_,e⟩
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  apply add_le_add le_rfl
  rw [mul_assoc (k:ℝ)]
  refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
  refine (history_le _ (fun _ => cod_nonneg _) _ _).trans ?_
  rw [Nat.cast_succ]
  exact mul_le_mul_of_nonneg_left (cod_anti le_sup_left) (by positivity)

end
end MixedSubstitution
