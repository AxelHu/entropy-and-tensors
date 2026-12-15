import BilinearMoments.RowLifts
import BilinearMoments.TwoQuotient

noncomputable section
namespace BilinearMoments
open Finset Function Module
open scoped Classical

variable {K V X : Type} [Field K] [AddCommGroup V] [Module K V]
  [AddCommGroup X] [Module K X] {ι : Type} {n s m l v r q j N b c d : ℕ}


open ExteriorSieve FactorialThreshold

variable [Fintype ι] (S : V →ₗ[K] (ι → X)) (i : ι)
variable {Y Z : Type} [AddCommGroup Y] [Module K Y] [AddCommGroup Z] [Module K Z]
variable (C : Stack K X ι →ₗ[K] (Y → Z → K))
variable (f : Y →ₗ[K] X) (g : Z →ₗ[K] X)

def jump (K : Type) [Field K] {X : Type} [AddCommGroup X] [Module K X]
    (i : ι) (H : Submodule K X) : Alt K (X ⧸ H) 2 →ₗ[K] Stack K X ι :=
  (LinearMap.single K (fun _ => Alt K X 2) i).comp (pull H.mkQ 2)

lemma no_rows (H : Submodule K X) (h : roof S ≤ H) :
    (jump K i H).range ≤ (rows S).ker := by
  rintro _ ⟨B,rfl⟩
  rw [LinearMap.mem_ker]
  funext v x
  change (∑ j, (Pi.single i (pull H.mkQ 2 B) : Stack K X ι) j ![S v j,x]) = 0
  rw [sum_eq_single i, Pi.single_eq_same]
  · have hv : H.mkQ (S v i) = 0 := (Submodule.Quotient.mk_eq_zero _).mpr (h (entry S v i))
    change B (H.mkQ ∘ ![S v i,x]) = 0
    have hh : H.mkQ ∘ ![S v i,x] = ![0,H.mkQ x] := by
      funext k
      fin_cases k
      · exact hv
      rfl
    rw [hh,zero_left]
  · intro j _ hj
    rw [Pi.single_eq_of_ne hj]
    rfl
  simp

def Visible : Prop := ∀ B : Alt K X 2, ∀ y z, C (Pi.single i B) y z = B ![f y,g z]

omit [Fintype ι] in
lemma visible_inj (hc : Visible i C f g) (H : Submodule K X)
    (hf : Surjective (H.mkQ.comp f)) (hg : Surjective (H.mkQ.comp g)) :
    Injective (C.comp (jump K i H)) := by
  intro A B he
  apply ext2
  intro u v
  obtain ⟨y,rfl⟩ := hf u
  obtain ⟨z,rfl⟩ := hg v
  have he' : C (Pi.single i (pull H.mkQ 2 A)) y z =
      C (Pi.single i (pull H.mkQ 2 B)) y z := congrFun (congrFun he y) z
  rw [hc,hc] at he'
  have hp : H.mkQ ∘ ![f y,g z] = ![H.mkQ (f y),H.mkQ (g z)] := by
    funext k
    fin_cases k <;> rfl
  change A (H.mkQ ∘ ![f y,g z]) = B (H.mkQ ∘ ![f y,g z]) at he'
  rw [hp] at he'
  exact he'


end BilinearMoments
end
