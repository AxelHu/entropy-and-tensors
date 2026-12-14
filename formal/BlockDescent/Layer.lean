import BlockDescent.Rectangle

/-! The layer pencil attached to a zero box. Ambient groups need not be finite. -/
namespace BlockDescent
open Submodule Function Finset
noncomputable section
variable {X Y H C : Type*} [AddCommGroup X] [AddCommGroup Y]
    [AddCommGroup H] [AddCommGroup C] {p q : ℕ}


abbrev Form (X Y C : Type*) [AddCommGroup X] [AddCommGroup Y] [AddCommGroup C] :=
  X →ₗ[ℤ] Y →ₗ[ℤ] C

def family (U : Submodule ℤ X) (V : Submodule ℤ Y) (C : Type*) [AddCommGroup C] :
    Submodule ℤ (Form X Y C) where
  carrier := {f | ∀ x ∈ U, ∀ y ∈ V, f x y = 0}
  zero_mem' := by simp
  add_mem' := by
    intro f g hf hg x hx y hy
    simp [hf x hx y hy,hg x hx y hy]
  smul_mem' := by
    intro a f hf x hx y hy
    simp [hf x hx y hy]

variable {U : Submodule ℤ X} {V : Submodule ℤ Y} {a : ℤ}

def grid (U : Submodule ℤ X) (a : ℤ) : Submodule ℤ (X ⧸ U) :=
  (a • LinearMap.id (R:=ℤ) (M:=X ⧸ U)).ker

def atLayer (U : Submodule ℤ X) (a : ℤ) (x : X) (h : a • x ∈ U) : grid U a :=
  ⟨U.mkQ x,show a • U.mkQ x = 0 by
    rw [←map_smul]
    exact (Submodule.Quotient.mk_eq_zero U).mpr h⟩

def rep (x : grid U a) : X := Quotient.out x.val

lemma rep_eq (x : grid U a) : U.mkQ (rep x) = x.val :=
  Submodule.Quotient.mk_out x.val

lemma rep_pass (x : grid U a) : a • rep x ∈ U := by
  apply (Submodule.Quotient.mk_eq_zero U).mp
  change U.mkQ (a • rep x) = 0
  rw [map_smul,rep_eq]
  exact x.property

lemma rep_change (f : family U V C) (x : grid U a) (y : grid V a)
    {u : X} {v : Y} (hu : U.mkQ u = x.val) (hv : V.mkQ v = y.val) :
    a • f.val u v = a • f.val (rep x) (rep y) := by
  have hx : u - rep x ∈ U := (Submodule.Quotient.eq U).mp (hu.trans (rep_eq x).symm)
  have hy : v - rep y ∈ V := (Submodule.Quotient.eq V).mp (hv.trans (rep_eq y).symm)
  have aux : a • v ∈ V := by
    apply (Submodule.Quotient.mk_eq_zero V).mp
    change V.mkQ (a • v) = 0
    rw [map_smul,hv]
    exact y.property
  have h₁ := f.property _ hx _ aux
  have h₂ := f.property _ (rep_pass x) _ hy
  simp only [map_smul,map_sub,LinearMap.smul_apply,LinearMap.sub_apply,
    smul_sub,sub_eq_zero] at h₁ h₂
  exact h₁.trans h₂

def layer (U : Submodule ℤ X) (V : Submodule ℤ Y) (C : Type*) [AddCommGroup C] (a : ℤ) :
    Pencil (family U V C) (grid U a) (grid V a) C where
  toFun f := {
    toFun := fun x => {
      toFun := fun y => a • f.val (rep x) (rep y)
      map_add' := fun y z => by
        rw [← rep_change f x (y+z) (rep_eq x)
          (show V.mkQ (rep y + rep z) = _ by rw [map_add,rep_eq,rep_eq]; rfl)]
        simp [smul_add]
      map_smul' := fun s y => by
        rw [← rep_change f x (s • y) (rep_eq x)
          (show V.mkQ (s • rep y) = _ by rw [map_smul,rep_eq]; rfl)]
        simp [smul_comm a s] }
    map_add' := fun x z => by
      ext y
      change a • f.val (rep (x+z)) (rep y) = _ + _
      rw [← rep_change f (x+z) y
        (show U.mkQ (rep x + rep z) = _ by rw [map_add,rep_eq,rep_eq]; rfl) (rep_eq y)]
      simp [smul_add]
    map_smul' := fun s x => by
      ext y
      change a • f.val (rep (s • x)) (rep y) = s • _
      rw [← rep_change f (s • x) y
        (show U.mkQ (s • rep x) = _ by rw [map_smul,rep_eq]; rfl) (rep_eq y)]
      simp [smul_comm a s] }
  map_add' f g := by
    ext x y
    change a • (f.val (rep x) (rep y) + g.val (rep x) (rep y)) = _ + _
    exact smul_add _ _ _
  map_smul' s f := by
    ext x y
    change a • s • f.val (rep x) (rep y) = s • a • _
    exact smul_comm _ _ _

end
end BlockDescent
