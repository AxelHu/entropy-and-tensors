import FourCopies.Pair
import Mathlib.Data.Matrix.Composition
import Mathlib.LinearAlgebra.Matrix.Reindex

/-! Reordering and regrouping orthogonal powers. -/
namespace FourCopies

variable {R : Type*} [Ring R] [StarRing R]

def Works (e : R) (n : ℕ) : Prop := Similar 1 (Matrix.scalar (Fin n) e)

section
variable {I J : Type*} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]

theorem reorder (e : R) (p : I ≃ J)
    (m : Similar 1 (Matrix.scalar I e)) : Similar 1 (Matrix.scalar J e) := by
  let u := Matrix.reindexAlgEquiv ℕ R p
  obtain ⟨x,hx⟩ := m
  have q : u (star x) = star (u x) := by ext; rfl
  have h : u (Matrix.scalar I e) = Matrix.scalar J e := by
    ext i j
    change Matrix.scalar I e (p.symm i) (p.symm j) = _
    simp [Matrix.diagonal_apply]
  exact ⟨u x,by rw [← q,← map_one u,← map_mul,← map_mul,hx,h]⟩

theorem relabel (e : R) (p : I ≃ J) :
    Similar 1 (Matrix.scalar I e) ↔ Similar 1 (Matrix.scalar J e) :=
  ⟨reorder e p,reorder e p.symm⟩

theorem tensor (I J : Type*) [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
    (e : R) :
    Similar 1 (Matrix.scalar (I × J) e) ↔ Similar 1 (Matrix.scalar I (Matrix.scalar J e)) := by
  let u := Matrix.compRingEquiv I J R
  have s (x) : u (star x) = star (u x) := by ext; rfl
  have h : u (Matrix.scalar I (Matrix.scalar J e)) = Matrix.scalar (I × J) e := by
    ext ⟨i,j⟩ ⟨k,l⟩
    change Matrix.scalar I (Matrix.scalar J e) i k j l =
        Matrix.scalar (I × J) e (i,j) (k,l)
    by_cases ik : i=k <;> simp [ik,Matrix.diagonal_apply]
  constructor
  · rintro ⟨x,hx⟩
    obtain ⟨a,rfl⟩ := u.surjective x
    exact ⟨a,u.injective (by rw [map_mul,map_mul,map_one,s,hx,h])⟩
  · rintro ⟨x,hx⟩
    exact ⟨u x,by rw [← s,← map_one u,← map_mul,← map_mul,hx,h]⟩

end

theorem regroup (e : R) (n d : ℕ) :
    Works e (n*d) ↔ Works (Matrix.scalar (Fin d) e) n :=
  (relabel e finProdFinEquiv.symm).trans (tensor _ _ _)

omit [StarRing R] in
theorem two_scalar (e : R) : Matrix.scalar (Fin 2) e = twin e := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [twin,join]

theorem four_layout (e : R) : Works e 4 ↔ Similar 1 (twin (twin e)) := by
  have p := regroup e 2 2
  unfold Works at *
  rwa [two_scalar,two_scalar] at p

theorem promote {e : R} (x : Similar 1 e) (n : ℕ) : Works e n := by
  obtain ⟨u,rfl⟩ := x
  have s : star (Matrix.scalar (Fin n) u) = Matrix.scalar (Fin n) (star u) := by
    ext i j
    by_cases ij : i=j <;> simp [ij,Ne.symm]
  exact ⟨Matrix.scalar (Fin n) u,by rw [s,map_mul,map_mul,map_one]⟩

theorem multiple {e : R} {d n : ℕ} (m : Works e d) (div : d ∣ n) : Works e n := by
  obtain ⟨k,rfl⟩ := div
  rw [mul_comm,regroup]
  exact promote m k

end FourCopies
