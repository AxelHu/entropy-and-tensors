import LayerCriterion.Sparse
import LayerCriterion.Layers

/-! A symmetric two-slot witness. Testing an identity in the constrained
target below will force DCC on principal ideals. -/
namespace LayerCriterion.Chase
open Finset Function
noncomputable section
variable {R : Type*} [CommRing R] {I J : Type*}

def frame (R I : Type*) [CommRing R] :
    Submodule R ((I → FreeOn R I) × (I → FreeOn R I)) where
  carrier := {x | ∀ i j, read j (x.1 i) = read i (x.2 j)}
  zero_mem' := by intro i j; simp
  add_mem' {x y} hx hy := by
    intro i j
    simp only [Prod.fst_add, Prod.snd_add, Pi.add_apply,map_add,hx i j,hy i j]
  smul_mem' r x hx := by
    intro i j
    simp only [Prod.smul_fst,Prod.smul_snd,Pi.smul_apply,map_smul,hx i j]

abbrev Rows (R I : Type*) [CommRing R] :=
  MultilinearMap R (fun _ : Bool => FreeOn R I) ↥(frame R I)

def transform : Rows R I where
  toFun x := ⟨(fun i => read i (x false) • x true,
    fun j => read j (x true) • x false),fun i j => by
      simp [mul_comm]⟩
  map_update_add' := by
    intro d x i u v
    apply Subtype.ext
    apply Prod.ext <;> funext k <;> cases i <;> simp [smul_add,add_smul]
  map_update_smul' := by
    intro d x i a u
    apply Subtype.ext
    apply Prod.ext <;> funext k <;> cases i <;> simp [mul_smul] <;> rw [smul_comm]

lemma transform_layer :
    Layer (fun _ => project) (transform : Rows R I) := by
  intro r x h
  have z (i : Bool) (j : I) : r * read j (x i) = 0 :=
    congrFun (congrArg Subtype.val (h i)) j
  apply Subtype.ext
  apply Prod.ext <;> funext k <;> simp [transform,← mul_smul,z]

def point (x y : FreeOn R I) (i : Bool) := if i then y else x

def basis (x : Space R I) : FreeOn R I := Finsupp.single x 1

@[simp] lemma proj_basis (x : Space R I) : project (basis x) = x := by
  simp [project,basis]

@[simp] lemma read_basis (i : I) : read i (basis (unit R i)) = 1 := by
  classical
  change (project (basis (unit R i))).val i = 1
  simp [unit_at]

lemma descend (l : FreeOn R I →ₗ[R] FreeOn R I) (h : ∀ x, project x = 0 → l x = 0) :
    ∃ u : Space R I →ₗ[R] FreeOn R I, ∀ x, u x = l (basis x) := by
  refine ⟨⟨⟨fun x => l (basis x),?_⟩,?_⟩,fun _ => rfl⟩
  · intro x y
    simp only
    rw [← sub_eq_zero,← map_add l,← map_sub l]
    apply h; simp
  · intro a x
    simp only [RingHom.id_apply]
    rw [← sub_eq_zero,← map_smul l,← map_sub l]
    apply h; simp

end
end LayerCriterion.Chase
