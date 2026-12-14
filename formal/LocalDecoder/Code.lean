import LocalDecoder.Arithmetic

/-! An integral presentation of a cyclic quotient of a finite p-group. -/
namespace LocalDecoder
open Finset
noncomputable section
variable {p n a b c d e t : ℕ} {ι : Type} [Fintype ι]

def raw (p : ℕ) (A : ι → ℕ) (I : Finset ι) : (ι → ℤ) →ₗ[ℤ] ℤ where
  toFun x := ∑ i ∈ I, (p:ℤ)^(A i)*x i
  map_add' x y := by simp [mul_add,Finset.sum_add_distrib]
  map_smul' c x := by simp [Finset.mul_sum, mul_left_comm]

variable {A N : ι → ℕ} {I : Finset ι} {x : ι → ℤ}

lemma raw_split [DecidableEq ι] (p : ℕ) (A : ι → ℕ) (I : Finset ι) (x : ι → ℤ) :
    raw p A univ x = raw p A I x + raw p A Iᶜ x := by
  exact (Finset.sum_add_sum_compl I (fun i => (p:ℤ)^(A i)*x i)).symm

omit [Fintype ι] in
lemma raw_killed (h : ∀ i ∈ I, a ≤ N i + A i) (z : project p N x = 0) :
    dv p a (raw p A I x) := by
  apply Finset.dvd_sum
  intro i hi
  exact (((proj_zero p N x).mp z i).scale (A i)).weaken (by have := h i hi; omega)

omit [Fintype ι] in
lemma raw_small (h : ∀ i ∈ I, a ≤ A i) (x : ι → ℤ) :
    dv p a (raw p A I x) := by
  apply Finset.dvd_sum
  intro i hi
  exact ((dv.base p (x i)).scale (A i)).weaken (by simpa using h i hi)

def chooseRep [NeZero p] (x : group p N) : ι → ℤ :=
  (proj_onto p N x).choose

omit [Fintype ι] in
lemma choose_proj [NeZero p] (x : group p N) : project p N (chooseRep x) = x :=
  (proj_onto p N x).choose_spec

def descend [NeZero p] (f : (ι → ℤ) →ₗ[ℤ] Cyc p a)
    (h : ∀ x, project p N x = 0 → f x = 0) :
    group p N →ₗ[ℤ] Cyc p a :=
  let g := fun x => f (chooseRep (N:=N) x)
  have e : ∀ x, g (project p N x) = f x := by
    intro x
    have s := h (chooseRep (project p N x)-x) (by rw [map_sub,choose_proj,sub_self])
    exact sub_eq_zero.mp (by rwa [map_sub] at s)
  { toFun := g
    map_add' := by
      intro x y
      obtain ⟨x,rfl⟩ := proj_onto p N x
      obtain ⟨y,rfl⟩ := proj_onto p N y
      rw [←map_add,e,e,e,map_add]
    map_smul' := by
      intro c x
      obtain ⟨x,rfl⟩ := proj_onto p N x
      rw [←map_smul,e,e,map_smul];rfl }

omit [Fintype ι] in
lemma descend_project [NeZero p] (f : (ι → ℤ) →ₗ[ℤ] Cyc p a)
    (h : ∀ x, project p N x = 0 → f x = 0) (x : ι → ℤ) :
    descend f h (project p N x) = f x := by
  have s := h (chooseRep (project p N x)-x) (by rw [map_sub,choose_proj,sub_self])
  exact sub_eq_zero.mp (by rwa [map_sub] at s)

def castLin (p a : ℕ) : ℤ →ₗ[ℤ] Cyc p a where
  toFun x := (x : Cyc p a)
  map_add' x y := Int.cast_add _ _
  map_smul' c x := by simp [zsmul_eq_mul]

structure Code (ι : Type) where
  B : ℕ
  A : ι → ℕ
  N : ι → ℕ
  period : ∀ i, B ≤ N i + A i
  onto : ∃ i, A i = 0

namespace Code
variable (p : ℕ) [NeZero p] (C : Code ι)

def obs : group p C.N →ₗ[ℤ] Cyc p C.B :=
  descend ((castLin p C.B).comp (raw p C.A univ)) fun _ hx =>
    (dv.cast _).mpr (raw_killed (fun i _ => C.period i) hx)

@[simp] lemma obs_project (x : ι → ℤ) :
    obs p C (project p C.N x) = (raw p C.A univ x : Cyc p C.B) :=
  descend_project _ _ _

lemma obs_onto : Function.Surjective (obs p C) := by
  classical
  intro z
  obtain ⟨i,hi⟩ := C.onto
  refine ⟨project p C.N (fun j => if j=i then (z.val:ℤ) else 0),?_⟩
  rw [obs_project]
  simp [raw,mul_ite,hi]

def U : Submodule ℤ (group p C.N) := LinearMap.ker (obs p C)

lemma index : Nat.card (group p C.N ⧸ U p C) = p^C.B := by
  exact (Nat.card_congr (LinearMap.quotKerEquivOfSurjective _ (obs_onto p C)).toEquiv).trans
    (Nat.card_zmod _)

@[simp] lemma member (x : ι → ℤ) :
    project p C.N x ∈ U p C ↔ dv p C.B (raw p C.A univ x) := by
  rw [U,LinearMap.mem_ker,obs_project,dv.cast]

end Code

end
end LocalDecoder
