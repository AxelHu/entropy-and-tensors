import CommutingGraph.Tests
import Mathlib.Topology.Constructions
import Mathlib.Topology.Algebra.Ring.Real

/-! Graph probabilities multiply under direct products of groups. -/
noncomputable section
namespace CommutingGraph
open Subgroup Finset Filter
open scoped Classical BigOperators commutatorElement Topology

lemma product_holds (A B : FG) (T : Test) (f : T.V → A.G × B.G) :
    holds ⊥ T.E f ↔ holds ⊥ T.E (fun i => (f i).1) ∧ holds ⊥ T.E (fun i => (f i).2) := by
  simp only [holds,Subgroup.mem_bot,commutatorElement_eq_one_iff_mul_comm,Prod.ext_iff,
    Prod.fst_mul,Prod.snd_mul,forall_and]

theorem product_profile (A B : FG) (T : Test) :
    (bundle (A.G × B.G)).profile T = A.profile T * B.profile T := by
  let g (x : T.V → A.G) : ℝ := if holds ⊥ T.E x then 1 else 0
  let h (y : T.V → B.G) : ℝ := if holds ⊥ T.E y then 1 else 0
  calc
    _ = 𝔼 p : (T.V → A.G) × (T.V → B.G), g p.1 * h p.2 := by
      change density (A.G × B.G) T.E = _
      unfold density
      refine Fintype.expect_equiv
        (Equiv.arrowProdEquivProdArrow T.V (fun _ => A.G) (fun _ => B.G)) _ _ fun f => ?_
      change (if holds ⊥ T.E f then (1:ℝ) else 0) =
        g (fun i => (f i).1) * h (fun i => (f i).2)
      unfold g h
      rw [product_holds A B T]
      by_cases he : holds ⊥ T.E (fun i => (f i).1) <;> simp [he]
    _ = _ := by
      rw [←Finset.univ_product_univ,Finset.expect_product]
      simp only [←Finset.mul_expect,←Finset.expect_mul]
      rfl

lemma scale_continuous (m n : ℕ) : Continuous (scale m n) :=
  continuous_pi fun T => (continuous_apply T).div_const _

lemma profile_product {I : Type*} {l : Filter I} {A B : I → FG} {w z : Profile}
    (ha : Tendsto (fun i => (A i).profile) l (𝓝 w))
    (hb : Tendsto (fun i => (B i).profile) l (𝓝 z)) :
    Tendsto (fun i => (bundle ((A i).G × (B i).G)).profile) l (𝓝 (fun T => w T * z T)) := by
  refine tendsto_pi_nhds.mpr fun T => ?_
  simp only [product_profile]
  exact (tendsto_pi_nhds.mp ha T).mul (tendsto_pi_nhds.mp hb T)

end CommutingGraph
