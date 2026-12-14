import CommutingGraph.Tests
import CommutingGraph.Grid

/-! Bounded periods give finitely many joint, not merely coordinatewise, profiles. -/
noncomputable section
namespace CommutingGraph
open Subgroup Finset
open scoped Classical BigOperators

variable {H : Type*} [Group H]

open scoped commutatorElement
variable [Fintype H]

def table (s n : ℕ) (P : Set (Fin s)) (R : Set (Fin s × Fin s)) (T : Test) : ℝ :=
  𝔼 f : T.V → Fin s, if (∀ i, f i ∈ P) ∧ (∀ a ∈ T.E, (f a.1,f a.2) ∈ R) then
    (n:ℝ)⁻¹ ^ T.e else 0

def templates (s n : ℕ) : Set Profile :=
  Set.range fun p : Set (Fin s) × Set (Fin s × Fin s) => table s n p.1 p.2

lemma templates_finite (s n : ℕ) : (templates s n).Finite := Set.finite_range _

def retained (J N : Subgroup H) (T : Test) := mass J N ∅ T.E

theorem retained_finite {U J N : Subgroup H} (h : stable J N) (hp : period U J N) :
    retained J N ∈ templates U.index (Nat.card N) := by
  let e : Fin U.index ≃ (H ⧸ U) :=
    (Fintype.equivFinOfCardEq (by rw [index_eq_card,Nat.card_eq_fintype_card])).symm
  let x (i : Fin U.index) : H := (e i).out
  let P : Set (Fin U.index) := {i | x i ∈ J}
  let R : Set (Fin U.index × Fin U.index) := {a | ⁅x a.1,x a.2⁆ ∈ N}
  refine ⟨(P,R),?_⟩
  ext T
  let g (f : T.V → H ⧸ U) := weight J N ∅ T.E (fun i => (f i).out)
  have hm : retained J N T = 𝔼 f, g f := by
    rw [retained,mass,←coset_mean U g]
    refine Finset.expect_congr rfl fun f _ => ?_
    unfold g weight
    rw [period_iff h hp T.E f]
  change table U.index (Nat.card N) P R T = retained J N T
  rw [hm,table]
  refine Fintype.expect_equiv ((Equiv.refl T.V).arrowCongr e) _ _ fun f => ?_
  simp only [g,weight,valid,holds,Finset.notMem_empty,IsEmpty.forall_iff,implies_true,true_and,
    size,cells_card]
  exact if_congr Iff.rfl rfl rfl

lemma center_template (G : Type) [Group G] [Fintype G] :
    (bundle G).profile ∈ templates (center G).index 1 := by
  have hp : period (center G) ⊤ ⊥ := by
    refine ⟨le_top,fun x hx y _ => ?_⟩
    rw [mem_bot,commutatorElement_eq_one_iff_mul_comm]
    exact (mem_center_iff.mp hx y).symm
  have he : (bundle G).profile = retained (⊤ : Subgroup G) ⊥ := by
    ext T
    change density G T.E = mass (⊤ : Subgroup G) ⊥ ∅ T.E
    simp [density,mass,weight,valid,inside,holds,size,cells_card]
  rw [he]
  simpa using retained_finite (stable_bot _) hp

end CommutingGraph
