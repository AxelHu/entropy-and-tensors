import LayerPacking.Bisection

/-! With three cuts of the *interval* (eight grandchildren) the coefficient
of each slot width obeys E ↦ 4E+3, not 8E+7. -/
namespace LayerPacking
open BiasCompression Submodule
noncomputable section
variable {p : ℕ} {X Y Z W : Type*} [AddCommGroup X] [AddCommGroup Y]
  [AddCommGroup Z] [AddCommGroup W]

variable [Finite X] [Finite Y] [Finite Z] {T : Tri X Y Z W}
  {U : Submodule ℤ X} {V : Submodule ℤ Y} {L : Submodule ℤ Z}

theorem interpolate (hp : p.Prime) (T : Tri X Y Z W) (j : ℕ) :
    Bridge p T (8^j) (4^j-1) (4^j-1) (4^j-1) := by
  induction j with
  | zero => simp only [pow_zero,sub_self]; exact bridge_base
  | succ j ih =>
    have h : 0 ≤ (4:ℝ)^j - 1 := sub_nonneg.mpr (one_le_pow₀ (by norm_num))
    have h' : 0 ≤ (1+2*((4:ℝ)^j-1)) := by linarith
    have s₁ : Bridge p _ _ _ _ _ := bridge_step (T:=rotate (rotate T)) hp h h h ih
    have s₂ : Bridge p _ _ _ _ _ := bridge_step (T:=rotate T) hp h' h' h s₁
    have s₃ : Bridge p _ _ _ _ _ := bridge_step (T:=T) hp (by linarith : 0 ≤ 1+2*(1+2*((4:ℝ)^j-1))) h' h' s₂
    rw [show (8:ℕ)^(j+1)=2*(2*(2*8^j)) by ring,
      show (4:ℝ)^(j+1)-1=1+2*(1+2*(4^j-1)) by ring]
    exact @s₃

lemma width_budget (U : Submodule ℤ X) {a b : ℕ} (h : b ≤ 8*(a+1)) :
    b * width p a b U ≤ 8 * cod p U := by
  have e : (b:ℝ) ≤ 8*((a:ℝ)+1) := by exact_mod_cast h
  have h' := mul_le_mul_of_nonneg_right e (drop_nonneg (p:=p) (depth p a U))
  unfold width
  linarith [drop_budget (p:=p) U a, mul_nonneg (Nat.cast_nonneg (α:=ℝ) b)
    (drop_nonneg (p:=p) (depth p (b-1) U))]

lemma window (hp : p.Prime) (hz : BoxZero T U V L) {B : ℝ}
    (c : cod p U + cod p V + cod p L ≤ B) {a b j : ℕ}
    (hab : a < b) (hs : b-a ≤ 8^j) (hd : b ≤ 8*(a+1)) :
    Cover p T (fun t => a ≤ t ∧ t ≤ b) (64 * B * 4^j) := by
  obtain ⟨D,E,F,h,e⟩ := (one_layer hp hz c a).join (one_layer hp hz c b)
    (R:=fun t => t=a ∨ t=b) (by intros;assumption) (c:=8*B) (by linarith)
  obtain ⟨A,P,Q,_,_,_,h',e'⟩ := interpolate hp T j hab hs (U:=D) (V:=E) (L:=F)
    (e a (Or.inl rfl)) (e b (Or.inr rfl))
  refine ⟨A,P,Q,?_,fun t ht => e' _ ht.1 ht.2⟩
  have hc : (b:ℝ) * (width p a b D + width p a b E + width p a b F) ≤ 64*B := by
    linarith [width_budget (p:=p) D hd,width_budget (p:=p) E hd,width_budget (p:=p) F hd]
  have B₀ : 0 ≤ B :=
    le_trans (add_nonneg (add_nonneg (cod_nonneg _) (cod_nonneg _)) (cod_nonneg _)) c
  linarith only [B₀,h,h',mul_le_mul_of_nonneg_left hc
    (sub_nonneg.mpr (one_le_pow₀ (by norm_num : (1:ℝ) ≤ 4) (n:=j)))]

lemma initial (hp : p.Prime) (hz : BoxZero T U V L) {B : ℝ}
    (c : cod p U + cod p V + cod p L ≤ B) (d : ℕ) :
    Cover p T (fun t => t < 8^d) (86 * B * 4^d) := by
  have h₀ : 0 ≤ B :=
    le_trans (add_nonneg (add_nonneg (cod_nonneg _) (cod_nonneg _)) (cod_nonneg _)) c
  induction d with
  | zero => exact (low_cover hp hz c 1).weaken (by simp) (by norm_num;linarith)
  | succ d ih =>
    have h : (8:ℕ)^d < 8^(d+1) := pow_lt_pow_right₀ (by norm_num) (by omega)
    apply ih.join (window hp hz c h (Nat.sub_le _ _) (by rw [pow_succ];omega))
    · intro t ht;omega
    · rw [pow_succ]
      linarith [mul_nonneg h₀ (pow_nonneg (by norm_num : (0:ℝ) ≤ 4) d)]

#print axioms interpolate

end
end LayerPacking
