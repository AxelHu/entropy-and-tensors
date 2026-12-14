import BlockDescent.Layer

/-! Replace every scalar and coefficient by its finite response table. -/
namespace BlockDescent
open Submodule Function Finset
noncomputable section
variable {X Y H C : Type*} [AddCommGroup X] [AddCommGroup Y]
    [AddCommGroup H] [AddCommGroup C] {p q : ℕ}


variable {ι : Type*} {U : Submodule ℤ X} {V : Submodule ℤ Y}

def Complete (U : Submodule ℤ X) (V : Submodule ℤ Y)
    (C : Type*) [AddCommGroup C] (b : ι → ℤ) : Prop :=
  ∀ a : ℤ, ∃ i, (∀ x : X ⧸ U, b i • x = a • x) ∧
    (∀ y : Y ⧸ V, b i • y = a • y) ∧ ∀ z : C, b i • z = a • z

lemma representatives (U : Submodule ℤ X) (V : Submodule ℤ Y) (C : Type*) [AddCommGroup C]
    [Finite (X ⧸ U)] [Finite (Y ⧸ V)] [Finite C] :
    ∃ m : ℕ, ∃ b : Fin m → ℤ, Complete U V C b := by
  classical
  let f (a : ℤ) := ((fun x : X ⧸ U => a • x),(fun y : Y ⧸ V => a • y),(fun z : C => a • z))
  letI := Fintype.ofFinite (Set.range f)
  let e := Fintype.equivFin (Set.range f)
  choose b hb using (show ∀ s : Set.range f, ∃ a, f a = s.val from fun s => s.property)
  refine ⟨_,fun i => b (e.symm i),fun a => ?_⟩
  let i := e ⟨f a, Set.mem_range_self _⟩
  have h : f (b (e.symm i)) = f a := by rw [hb]; simp [i]
  exact ⟨i,congrFun (congrArg Prod.fst h),
    congrFun (congrArg (fun p => p.2.1) h),congrFun (congrArg (fun p => p.2.2) h)⟩

def table (U : Submodule ℤ X) (V : Submodule ℤ Y) (C : Type*) [AddCommGroup C]
    (b : ι → ℤ) :
    family U V C →ₗ[ℤ] ((i : ι) → Form (grid U (b i)) (grid V (b i)) C) :=
  LinearMap.pi (fun i => layer U V C (b i))

instance table_finite [Finite ι] [Finite (X ⧸ U)] [Finite (Y ⧸ V)] [Finite C]
    (b : ι → ℤ) : Finite (table U V C b).range := by
  haveI : ∀ i, Finite (Form (grid U (b i)) (grid V (b i)) C) := by
    intro i
    haveI := BiasCompression.hom_finite (grid V (b i)) C
    exact BiasCompression.hom_finite _ _
  infer_instance

def test (U : Submodule ℤ X) (V : Submodule ℤ Y) (C : Type*) [AddCommGroup C]
    (b : ι → ℤ) (i : ι) :
    Pencil (table U V C b).range (grid U (b i)) (grid V (b i)) C where
  toFun h := h.val i
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

variable {b : ι → ℤ}

def realize (w : (table U V C b).range) : family U V C :=
  Classical.choose w.property

lemma realizes (w : (table U V C b).range) (i : ι)
    (x : grid U (b i)) (y : grid V (b i)) :
    test U V C b i w x y = b i • (realize w).val (rep x) (rep y) := by
  have h : table U V C b (realize w) = w.val := Classical.choose_spec w.property
  exact (LinearMap.congr_fun (LinearMap.congr_fun (congrFun h i) x) y).symm

end
end BlockDescent
