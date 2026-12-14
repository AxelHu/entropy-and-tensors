import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Dimension.Free
import Mathlib.Tactic.Linarith

/-! Slice rank in the zero-box presentation. The ambient spaces may
be padded if the factors differ in size. -/
namespace SliceDescent
open Finset Module
noncomputable section
variable {I : Type*} [Fintype I] {K : Type*} [Field K]
  {V : Type*} [AddCommGroup V] [Module K V]
  {W : Type*} [Zero W]

def cod (A : Submodule K V) : ℕ := finrank K V - finrank K A

def bill (A : I → Submodule K V) : ℕ := ∑ i, cod (A i)

def Vanish (T : (I → V) → W) (A : I → Submodule K V) : Prop :=
  ∀ x, (∀ i, x i ∈ A i) → T x = 0

def sr (K : Type*) [Field K] {V : Type*} [AddCommGroup V] [Module K V]
    (T : (I → V) → W) : ℕ :=
  sInf {n | ∃ A : I → Submodule K V, Vanish T A ∧ n = bill A}

variable {T : (I → V) → W} {A : I → Submodule K V}

omit [Fintype I] in
lemma cod_eq [FiniteDimensional K V] (U : Submodule K V) :
    cod U + finrank K U = finrank K V := Nat.sub_add_cancel U.finrank_le

omit [Fintype I] in
lemma cod_le (U : Submodule K V) : cod U ≤ finrank K V := Nat.sub_le ..

omit [Fintype I] in
lemma cod_anti [FiniteDimensional K V] {U D : Submodule K V} (h : U ≤ D) :
    cod D ≤ cod U := Nat.sub_le_sub_left (Submodule.finrank_mono h) _

lemma sr_le (h : Vanish T A) : sr K T ≤ bill A :=
  Nat.sInf_le (show bill A ∈ {n | ∃ U : I → Submodule K V,
    Vanish T U ∧ n = bill U} from ⟨A,h,rfl⟩)

lemma optimal (K : Type*) [Field K] {V : Type*} [AddCommGroup V] [Module K V]
    {T : (I → V) → W} (h : T 0 = 0) :
    ∃ A : I → Submodule K V, Vanish T A ∧ sr K T = bill A := by
  have e : Vanish T (fun _ => (⊥ : Submodule K V)) := by
    intro x hx
    have eq : x = 0 := funext fun i => (Submodule.mem_bot K).mp (hx i)
    rwa [eq]
  exact Nat.sInf_mem (s := {n | ∃ U : I → Submodule K V, Vanish T U ∧ n = bill U})
    ⟨_,_,e,rfl⟩

end
end SliceDescent
