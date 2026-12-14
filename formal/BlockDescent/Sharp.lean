import BlockDescent.Split
import Mathlib.Data.ZMod.Basic

/-! A cyclic group of order four already forces one full label. -/
namespace BlockDescent
open Submodule Function Finset
noncomputable section
abbrev Four := ZMod 4
variable {n : ℕ}

def even : Submodule ℤ Four :=
  ((2 : ℤ) • LinearMap.id (R:=ℤ) (M:=Four)).range

lemma even_mul {a b : Four} (ha : a ∈ even) (hb : b ∈ even) : a * b = 0 := by
  obtain ⟨x,rfl⟩ := ha
  obtain ⟨y,rfl⟩ := hb
  change ((2:ℤ) • x) * ((2:ℤ) • y) = 0
  revert x y
  decide

def cell (i j : Fin n) : family (block even n) (block even n) Four :=
  ⟨(LinearMap.mul ℤ Four).compl₁₂ (LinearMap.proj i) (LinearMap.proj j),
   fun x hx y hy => even_mul ((block_iff x).mp hx i) ((block_iff y).mp hy j)⟩

lemma lift_ne {K : Submodule ℤ (Fin n → Four)} (h : K ≤ block even n)
    (ne : K ≠ ⊥) :
    ∃ (x : Fin n → Four) (i : Fin n), (2:ℤ) • x ∈ K ∧ (2:ℤ) • x i ≠ 0 := by
  obtain ⟨z,hz,hz'⟩ := Submodule.exists_mem_ne_zero_of_ne_bot ne
  choose x hx using (show ∀ i, ∃ t : Four, (2:ℤ) • t = z i from (block_iff z).mp (h hz))
  obtain ⟨i,hi⟩ := Function.ne_iff.mp hz'
  exact ⟨x,i,(funext hx : (2:ℤ) • x = z).symm ▸ hz,by rw [hx]; exact hi⟩

theorem sharp {K L : Submodule ℤ (Fin n → Four)}
    (hK : K ≤ block even n) (hL : L ≤ block even n)
    (h : Split.{0,0} even even K L) : K = ⊥ ∨ L = ⊥ := by
  by_contra! bad
  obtain ⟨x,i,hx,hi⟩ := lift_ne hK bad.1
  obtain ⟨y,j,hy,hj⟩ := lift_ne hL bad.2
  have odd : ∀ a b : Four, (2:ℤ) • a ≠ 0 → (2:ℤ) • b ≠ 0 → (2:ℤ) • (a*b) ≠ 0 := by
    decide
  apply odd (x i) (y j) hi hj
  obtain ⟨P,Q,e⟩ := h Four (cell i j)
  have kx : K.mkQ ((2:ℤ) • x) = 0 := (Submodule.Quotient.mk_eq_zero K).mpr hx
  have ly : L.mkQ ((2:ℤ) • y) = 0 := (Submodule.Quotient.mk_eq_zero L).mpr hy
  rw [map_smul] at kx ly
  change (2:ℤ) • (cell i j).val x y = 0
  rw [e,smul_add,←LinearMap.smul_apply,←map_smul P,kx,
    ←LinearMap.smul_apply,←map_smul Q,ly]
  simp

end
end BlockDescent
