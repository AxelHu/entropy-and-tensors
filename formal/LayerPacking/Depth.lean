import BiasCompression.Trilinear

/-! Logarithmic codimension and the descending lengths of p-power layers. -/
namespace LayerPacking
open BiasCompression Submodule
noncomputable section
variable {p : ℕ} {X Y Z W : Type*} [AddCommGroup X] [AddCommGroup Y]
  [AddCommGroup Z] [AddCommGroup W]

def depth (p t : ℕ) (U : Submodule ℤ X) : Submodule ℤ X :=
  U.comap (p^t • LinearMap.id : X →ₗ[ℤ] X)

@[simp] lemma mem_depth {t : ℕ} {U : Submodule ℤ X} {x : X} :
    x ∈ depth p t U ↔ p^t • x ∈ U := Iff.rfl

@[simp] lemma depth_zero (U : Submodule ℤ X) : depth p 0 U = U := by ext; simp

lemma depth_add (U : Submodule ℤ X) (s t : ℕ) :
    depth p (s+t) U = depth p t (depth p s U) := by
  ext; simp only [mem_depth, pow_add, mul_smul]

lemma depth_mono {U V : Submodule ℤ X} (h : U ≤ V) (t : ℕ) :
    depth p t U ≤ depth p t V := Submodule.comap_mono h

lemma depth_incr (U : Submodule ℤ X) {s t : ℕ} (h : s ≤ t) :
    depth p s U ≤ depth p t U := by
  obtain ⟨a,rfl⟩ := Nat.exists_eq_add_of_le h
  rw [depth_add]
  exact fun _ hx => (depth p s U).nsmul_mem hx _

def cod (p : ℕ) (U : Submodule ℤ X) : ℝ := (vol X - vol U) / Real.log p

def dropP (p : ℕ) (U : Submodule ℤ X) := cod p U - cod p (depth p 1 U)

lemma lg_pos (hp : p.Prime) : 0 < Real.log p :=
  Real.log_pos (by exact_mod_cast hp.one_lt)

lemma div_mono_p {a b : ℝ} (h : a ≤ b) : a / Real.log p ≤ b / Real.log p := by
  by_cases hp : p = 0
  · simp [hp]
  exact div_le_div_of_nonneg_right h (Real.log_nonneg (by exact_mod_cast Nat.pos_of_ne_zero hp))

@[simp] lemma cod_top : cod p (⊤ : Submodule ℤ X) = 0 := by rw [cod,vol_top,sub_self,zero_div]

variable [Finite X]

lemma cod_anti {U V : Submodule ℤ X} (h : U ≤ V) : cod p V ≤ cod p U :=
  div_mono_p (sub_le_sub_left (mono h) _)

lemma cod_nonneg (U : Submodule ℤ X) : 0 ≤ cod p U := by
  simpa using cod_anti (p:=p) (le_top (a:=U))

lemma cod_inf (U V : Submodule ℤ X) : cod p (U ⊓ V) ≤ cod p U + cod p V := by
  rw [cod,cod,cod, ← add_div]
  apply div_mono_p
  have h : vol (U ⊔ V : Submodule ℤ X) ≤ vol X := by
    simpa only [vol_top] using mono (le_top (a:=U ⊔ V))
  linarith [modulus U V]

lemma drop_nonneg (U : Submodule ℤ X) : 0 ≤ dropP p U := by
  apply sub_nonneg.mpr
  exact cod_anti fun _ hx => U.nsmul_mem hx _

lemma drop_formula (U : Submodule ℤ X) :
    dropP p U = cod p (U ⊔ LinearMap.range (p^1 • LinearMap.id : X →ₗ[ℤ] X)) := by
  let D := (p^1 • LinearMap.id : X →ₗ[ℤ] X)
  have h := rk_ker ⊤ U D
  rw [rk,Submodule.map_top,vol_top,top_inf_eq] at h
  rw [dropP,cod,cod,cod,← sub_div]
  change (vol X - vol U - (vol X - vol (U.comap D))) / _ = (vol X - vol (U ⊔ D.range : Submodule ℤ X)) / _
  congr 1; linarith

lemma drop_anti {U V : Submodule ℤ X} (h : U ≤ V) : dropP p V ≤ dropP p U := by
  rw [drop_formula,drop_formula]
  exact cod_anti (sup_le_sup_right h _)

lemma scales (U : Submodule ℤ X) (n : ℕ) :
    n * dropP p (depth p n U) ≤ cod p U - cod p (depth p n U) ∧
    cod p U - cod p (depth p n U) ≤ n * dropP p U := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h := drop_anti (p:=p) (depth_incr (p:=p) U (Nat.le_succ n))
    have h' : dropP p (depth p n U) ≤ dropP p U :=
      drop_anti fun _ hx => U.nsmul_mem hx _
    have e : cod p (depth p (n+1) U) = cod p (depth p n U) - dropP p (depth p n U) := by
      rw [depth_add, dropP]; ring
    push_cast
    constructor
    · linarith [mul_le_mul_of_nonneg_left h (Nat.cast_nonneg (α:=ℝ) n)]
    · linarith

lemma drop_budget (U : Submodule ℤ X) (n : ℕ) :
    ((n:ℝ)+1) * dropP p (depth p n U) ≤ cod p U := by
  have h := (scales (p:=p) U n).1
  unfold dropP at *
  linarith [cod_nonneg (p:=p) (depth p 1 (depth p n U))]

end
end LayerPacking
