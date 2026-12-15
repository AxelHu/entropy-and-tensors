import BilinearMoments.Assembly
import BilinearMoments.Family

noncomputable section
namespace BilinearMoments
open Finset Function Module
open scoped Classical

variable {K V X : Type} [Field K] [AddCommGroup V] [Module K V]
  [AddCommGroup X] [Module K X] {ι : Type} {n s m l v r q j N b c d : ℕ}


open ExteriorSieve FactorialThreshold

lemma rows_strip (P : Submodule K V) (A : Alt K V 2) :
    A ∈ strip P 2 ↔ ∀ v, bil A v ∈ P.dualAnnihilator := by
  rw [in_strip]
  constructor
  · intro h v
    rw [Submodule.mem_dualAnnihilator]
    intro w hw
    have he : A.curryLeft w = 0 := h hw
    have h₀ : bil A w v = 0 := congrArg (fun t : Alt K V 1 => t ![v]) he
    rw [reflect _ v w,h₀,neg_zero]
  intro h w hw
  rw [LinearMap.mem_ker]
  apply AlternatingMap.ext
  intro x
  have hw' := h (x 0)
  rw [Submodule.mem_dualAnnihilator] at hw'
  have he := hw' w hw
  have hx : x = ![x 0] := by funext i; fin_cases i; rfl
  rw [hx]
  change bil A w (x 0) = 0
  rw [reflect,he,neg_zero]

def valuePair (x y : V) : Alt K V 2 →ₗ[K] K where
  toFun F := F ![x,y]
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

variable [Fintype ι] (P : Option ι → Submodule K V)

lemma as_family :
    exterior (fun i => (P i).dualAnnihilator) =
    family (fun i => strip (P i) 2) ⊓ LinearMap.ker summation := by
  apply le_antisymm
  · intro F hF
    refine ⟨fun i => (rows_strip (P i) (F i)).mpr (hF.2 i),?_⟩
    change summation (K:=K) F = 0
    rw [addall]
    apply ext2
    intro x y
    change (valuePair x y) (∑ i, F i) = 0
    rw [map_sum]
    exact hF.1 x y
  intro F hF
  refine ⟨?_,fun i => (rows_strip (P i) (F i)).mp (hF.1 i)⟩
  intro x y
  have hz : summation (K:=K) F = 0 := hF.2
  rw [addall] at hz
  have hv := congrArg (valuePair x y) hz
  rw [map_sum,map_zero] at hv
  exact hv

lemma def_count [FiniteDimensional K V] (hr : ∀ i, cod (P i) = r) :
    finrank K (exterior (fun i => (P i).dualAnnihilator)) + finrank K ↥(⨆ i, strip (P i) 2)
      = (Fintype.card ι + 1)*r.choose 2 := by
  have hh := family_count (fun i => strip (P i) 2)
  rw [as_family]
  refine hh.trans ?_
  simp [rank_strip,hr]


end BilinearMoments
end
