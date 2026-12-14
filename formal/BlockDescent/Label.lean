import BlockDescent.Layer

/-! A block label stores the observations and one dual partner symbol per column. -/
namespace BlockDescent
open Submodule Function Finset
noncomputable section
variable {X Y H C : Type*} [AddCommGroup X] [AddCommGroup Y]
    [AddCommGroup H] [AddCommGroup C] {p q : ℕ}


variable {U : Submodule ℤ X} {V : Submodule ℤ Y} {n k : ℕ}

def block (U : Submodule ℤ X) (n : ℕ) : Submodule ℤ (Fin n → X) :=
  Submodule.pi Set.univ (fun _ => U)

lemma block_iff (x : Fin n → X) : x ∈ block U n ↔ ∀ i, x i ∈ U := by
  simp [block,Submodule.mem_pi]

def row (f : Fin n → family U V C) (x : Fin n → X) : Y →ₗ[ℤ] C :=
  ∑ i, (f i).val (x i)

@[simp] lemma row_apply (f : Fin n → family U V C) (x : Fin n → X) (y : Y) :
    row f x y = ∑ i, (f i).val (x i) y := by
  simp [row]

def label (f : Fin k → Fin n → family U V C) : Submodule ℤ (Fin n → X) where
  carrier := {x | (∀ i, x i ∈ U) ∧ ∀ j y, row (f j) x y = 0}
  zero_mem' := by simp
  add_mem' := by
    intro x z hx hz
    refine ⟨fun i => U.add_mem (hx.1 i) (hz.1 i),fun j y => ?_⟩
    have h := hx.2 j y
    have g := hz.2 j y
    rw [row_apply] at h g
    simp [sum_add_distrib,h,g]
  smul_mem' := by
    intro a x hx
    refine ⟨fun i => U.smul_mem a (hx.1 i),fun j y => ?_⟩
    have h := hx.2 j y
    rw [row_apply] at h
    simp [←Finset.smul_sum,h]

lemma label_le (f : Fin k → Fin n → family U V C) : label f ≤ block U n :=
  fun x hx => (block_iff x).mpr hx.1

def correction (U : Submodule ℤ X) (x : X) := x - Quotient.out (U.mkQ x)

lemma corrected (U : Submodule ℤ X) (x : X) : correction U x ∈ U :=
  (Submodule.Quotient.eq U).mp (Submodule.Quotient.mk_out (U.mkQ x)).symm

def code (f : Fin k → Fin n → family U V C) (x : Fin n → X) :
    (Fin n → X ⧸ U) × (Fin k → (Y ⧸ V) →ₗ[ℤ] C) :=
  ⟨fun i => U.mkQ (x i),fun j => V.liftQ (row (f j) (fun i => correction U (x i))) (by
    intro y hy
    apply LinearMap.mem_ker.mpr
    rw [row_apply]
    exact Finset.sum_eq_zero (fun i _ => (f j i).property _ (corrected _ _) _ hy))⟩

lemma code_eq {f : Fin k → Fin n → family U V C} {x z : Fin n → X}
    (h : code f x = code f z) : x - z ∈ label f := by
  have hh (i : Fin n) : U.mkQ (x i) = U.mkQ (z i) := congrFun (congrArg Prod.fst h) i
  refine ⟨fun i => (Submodule.Quotient.eq U).mp (hh i),fun j y => ?_⟩
  have eq : row (f j) (fun i => correction U (x i)) y =
      row (f j) (fun i => correction U (z i)) y :=
    LinearMap.congr_fun (congrFun (congrArg Prod.snd h) j) (V.mkQ y)
  simp only [row_apply,correction,map_sub,LinearMap.sub_apply,Finset.sum_sub_distrib,hh] at eq
  simp only [row_apply,Pi.sub_apply,map_sub,LinearMap.sub_apply,Finset.sum_sub_distrib]
  exact sub_eq_zero.mpr (sub_left_inj.mp eq)

theorem price [Finite (X ⧸ U)] [Finite (Y ⧸ V)] [Finite C] [IsAddCyclic C]
    (f : Fin k → Fin n → family U V C) :
    Finite ((Fin n → X) ⧸ label f) ∧
    Nat.card ((Fin n → X) ⧸ label f) ≤ Nat.card (X ⧸ U) ^ n * Nat.card (Y ⧸ V) ^ k := by
  let F (z : (Fin n → X) ⧸ label f) := code f (Quotient.out z)
  haveI := BiasCompression.hom_finite (Y ⧸ V) C
  have inj : Injective F := by
    intro x z e
    have t := (Submodule.Quotient.eq (label f)).mpr (code_eq e)
    simpa only [Submodule.Quotient.mk_out] using t
  refine ⟨Finite.of_injective F inj, (Nat.card_le_card_of_injective F inj).trans ?_⟩
  rw [Nat.card_prod,Nat.card_fun,Nat.card_fun,Nat.card_fin,Nat.card_fin]
  exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (BiasCompression.dual_size (Y ⧸ V) C) _)

def reverse (f : family U V C) : family V U C :=
  ⟨f.val.flip,fun y hy x hx => f.property x hx y hy⟩

end
end BlockDescent
