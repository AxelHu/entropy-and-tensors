import MixedSubstitution.Chain

/-! The coarse/fine grid at the cubic scale. -/
namespace MixedSubstitution
open LayerPacking
open BiasCompression Submodule
noncomputable section
variable {p : ℕ} {X Y Z W : Type*} [AddCommGroup X] [AddCommGroup Y]
  [AddCommGroup Z] [AddCommGroup W]

open SlidingPencil
variable [Finite X]

def plusPower (p v : ℕ) (A : Submodule ℤ X) :=
  A ⊔ LinearMap.range (scale p v)

omit [Finite X] in
lemma plusPower_le (A : Submodule ℤ X) {v w : ℕ} (hv : v ≤ w) :
    plusPower p w A ≤ plusPower p v A := by
  apply sup_le_sup_left
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le hv
  rintro _ ⟨x,rfl⟩
  exact ⟨p^j • x,show p^v • (p^j • x) = p^(v+j) • x by rw [pow_add,mul_smul]⟩

lemma plusPower_cost (A : Submodule ℤ X) (v : ℕ) :
    cod p (plusPower p v A) ≤ v * dropP p A := by
  rw [plusPower,truncation];exact (scales A v).2

lemma plusPower_grid (hp : p.Prime) (hX : Primary p X) (U : Submodule ℤ X) (m v : ℕ) :
    ∃ J : Submodule ℤ X, cod p J ≤ 32 * v * cod p U ∧
      ∀ t, t < 32*m → ∀ x : X, p^t • x ∈ J →
        ∃ y ∈ plusPower p v (depth p m U), p^t • x = p^t • y := by
  let A := depth p m U
  let H := plusPower p v A
  obtain ⟨J,_,c,e⟩ := simultaneous_tiles hp hX H (32*m)
  refine ⟨J,c.trans ?_,?_⟩
  · have h₁ := mul_le_mul_of_nonneg_left (drop_budget (p:=p) U m)
      (by positivity : (0:ℝ) ≤ 32*v)
    have h₂ := mul_le_mul_of_nonneg_left (plusPower_cost (p:=p) A v)
      (by positivity : (0:ℝ) ≤ 1+((32*m:ℕ):ℝ))
    push_cast at h₂ ⊢
    change (1+32*(m:ℝ)) * cod p (plusPower p v A) ≤ _
    unfold A at *
    linarith [mul_nonneg (Nat.cast_nonneg (α:=ℝ) v) (drop_nonneg (p:=p) (depth p m U))]
  intro t ht x hx
  have he := e 0 t ht.le
  rw [zero_add,tile,depth_zero,zero_add] at he
  obtain ⟨a,ha,b,hb,rfl⟩ := Submodule.mem_sup.mp (he hx)
  exact ⟨a,ha,by rw [smul_add,show p^t • b = 0 from hb,add_zero]⟩

lemma cubic_grid (hp : p.Prime) (U : Submodule ℤ X) {v m : ℕ}
    (hv : 1 ≤ v) (hm : v^3 = m) :
    let A := depth p m U
    let H := plusPower p v A
    let K := plusPower p (4*v^2) A
    ∃ D : Submodule ℤ X, cod p D ≤ 2016 * v * cod p U ∧
      ∀ t, t < 32*m → H ⊓ depth p t D ≤
        profile p H K (t+v) ⊔ depth p (v^2) (profile p H K (t-5*v^2)) := by
  intro A H K
  have hv₂ : v ≤ v^2 := by nlinarith
  have hm₂ : v^2 ≤ m := by rw [←hm,show v^3=v^2*v by ring];nlinarith
  have he : 32*v * v^2 = 32*m := by rw [←hm];ring
  have hk : K ≤ H := plusPower_le A (by omega)
  have hK : ∀ x : X, p^(4*v^2) • x ∈ K := fun x => Submodule.mem_sup_right ⟨x,rfl⟩
  obtain ⟨D,c,e⟩ := chain_cost hp hk hK (v^2) v v 5 (32*v) (36*m)
    (by rw [sq]) (by rw [he];omega)
  rw [he] at e
  refine ⟨D,?_,e⟩
  have h₁ : dropP p K ≤ dropP p A := drop_anti le_sup_left
  have h₂ : cod p K ≤ 4 * (v:ℝ)^2 * dropP p A := by
    have g := plusPower_cost (p:=p) A (4*v^2)
    push_cast at g
    exact g
  have h₃ : (m:ℝ)*dropP p A ≤ cod p U := by
    unfold A;linarith [drop_budget (p:=p) U m,drop_nonneg (p:=p) (depth p m U)]
  have hv' : (0:ℝ) < v := by exact_mod_cast hv
  push_cast at c
  apply le_of_mul_le_mul_left _ (by positivity : (0:ℝ) < (v:ℝ)^2)
  linarith only [c,mul_le_mul_of_nonneg_left h₁
    (by positivity : (0:ℝ) ≤ 1152*m*(v:ℝ)^3),
    mul_le_mul_of_nonneg_left h₂ (by positivity : (0:ℝ) ≤ 216*m*v),
    mul_le_mul_of_nonneg_left h₃ (by positivity : (0:ℝ) ≤ 2016*(v:ℝ)^3)]

end
end MixedSubstitution
