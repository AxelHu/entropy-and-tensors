import LayerPacking.Cut

/-! Low layers, a short--short correction, and truncation of simultaneous pivots. -/
namespace LayerPacking
open BiasCompression Submodule
noncomputable section
variable {p : ℕ} {X Y Z W : Type*} [AddCommGroup X] [AddCommGroup Y]
  [AddCommGroup Z] [AddCommGroup W]

variable [Finite X]

lemma cut_budget (hp : p.Prime) (H U : Submodule ℤ X) {s t : ℕ} {k : ℝ}
    (h : depth p s U ≤ depth p t H) (hk : 0 ≤ k) (ht : (t:ℝ) ≤ k*(s+1)) :
    ∃ K : Submodule ℤ X, depth p t K ≤ depth p t H ∧ cod p K ≤ (1+k) * cod p U := by
  obtain ⟨K,_,e,c⟩ := cut_cost hp H t
  have h₁ : U ≤ depth p s U := fun _ hu => U.nsmul_mem hu _
  refine ⟨K,e.le,c.trans ?_⟩
  rw [add_mul,one_mul]
  refine add_le_add (cod_anti (h₁.trans h)) ?_
  apply le_trans (mul_le_mul_of_nonneg_left (drop_anti (p:=p) h) (Nat.cast_nonneg t))
  apply le_trans (mul_le_mul_of_nonneg_right ht (drop_nonneg _))
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left (drop_budget U s) hk

lemma short_available (hp : p.Prime) (U : Submodule ℤ X) (t : ℕ) :
    ∃ K : Submodule ℤ X, cod p K ≤ 4 * cod p U ∧ ∀ x ∈ depth p t K,
      ∃ y ∈ depth p (t/3) U, p^t • x = p^t • y := by
  let A := depth p (t/3) U
  let H := A.map (p^t • LinearMap.id : X →ₗ[ℤ] X)
  have ha : A ≤ depth p t H := fun x hx => ⟨x,hx,rfl⟩
  have ht : (t:ℝ) ≤ 3*((t/3:ℕ)+1:ℝ) := by exact_mod_cast (show t ≤ 3*(t/3+1) by omega)
  obtain ⟨K,h,c⟩ := cut_budget hp H U ha (by norm_num) ht
  refine ⟨K,by norm_num at c; exact c,fun x hx => ?_⟩
  obtain ⟨y,hy,e⟩ := (mem_depth.mp (h hx) : p^t • x ∈ H)
  exact ⟨y,hy,e.symm⟩

lemma cross_available (hp : p.Prime) (U : Submodule ℤ X) (m : ℕ) :
    ∃ K : Submodule ℤ X, cod p K ≤ 3 * cod p U ∧ ∀ t : ℕ, 4*m ≤ t →
      ∀ x ∈ depth p t K, ∃ y ∈ U, p^t • x = p^(2*m) • y := by
  let H := U.map (p^(2*m) • LinearMap.id : X →ₗ[ℤ] X)
  have ha : depth p (2*m) U ≤ depth p (4*m) H := by
    intro x hx
    rw [mem_depth,show 4*m = 2*m+2*m by omega,pow_add,mul_smul]
    exact ⟨_,hx,rfl⟩
  have ht : ((4*m:ℕ):ℝ) ≤ 2*(((2*m:ℕ):ℝ)+1) := by push_cast; linarith
  obtain ⟨K,h,c⟩ := cut_budget hp H U ha (by norm_num) ht
  refine ⟨K,by norm_num at c; exact c,fun t hl x hx => ?_⟩
  obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le hl
  rw [mem_depth,pow_add,mul_smul] at hx
  obtain ⟨y,hy,e⟩ := mem_depth.mp (h (mem_depth.mpr hx))
  rw [pow_add,mul_smul]
  exact ⟨y,hy,e.symm⟩

lemma high_available (hp : p.Prime) (U : Submodule ℤ X) (m : ℕ) :
    ∃ K : Submodule ℤ X, cod p K ≤ 2 * cod p (depth p m U) ∧
      ∀ t, 2*m ≤ t → depth p t K ≤ depth p t U := by
  obtain ⟨K,hK,e,h⟩ := choose_cut hp U (2*m)
  have h₁ : cod p (depth p m K) ≤ cod p (depth p m U) := cod_anti (depth_mono hK _)
  have h₃ := (scales (p:=p) K m).2
  have h₄ := drop_budget (p:=p) (depth p m K) m
  rw [← depth_add,← two_mul] at h₄
  have h₅ := cut_drop K _ h
  refine ⟨K,?_,?_⟩
  · linarith [mul_le_mul_of_nonneg_left h₅ (Nat.cast_nonneg (α:=ℝ) m),drop_nonneg (p:=p) (depth p (2*m) K)]
  · intro t ht
    obtain ⟨a,rfl⟩ := Nat.exists_eq_add_of_le ht
    rw [depth_add,depth_add,e]

end
end LayerPacking
