import CommutingGraph.WellOrder

/-! The four-label path is one of the graph tests in the classification. -/
noncomputable section
namespace CommutingGraph
open Subgroup Finset Filter
open scoped Classical BigOperators commutatorElement Topology

def pEdges : Finset (Fin 4 × Fin 4) := {(2,0),(1,0),(3,1)}

def pFour : Test where
  V := Fin 4
  decV := inferInstance
  finV := inferInstance
  E := pEdges
  he := ⟨(2,0),Finset.mem_insert_self _ _⟩
  hs := by unfold Simple pEdges;decide
  hc := by unfold Covered adj pEdges;decide

lemma pFour_eval (A : FG) : A.profile pFour = path A.G := by
  let g (f : Fin 4 → A.G) := if holds ⊥ pEdges f then (1:ℝ) else 0
  change (𝔼 f, g f) = _
  rw [←put_mean g 3,←put_mean _ 2,←put_mean _ 1,←put_mean _ 0]
  have he (f : Fin 4 → A.G) (x y a b : A.G) :
      g (put (put (put (put f 0 x) 1 y) 2 a) 3 b) =
        if Commute a x ∧ Commute y x ∧ Commute b y then 1 else 0 := by
    simp [g,holds,pEdges,put,Subgroup.mem_bot,commutatorElement_eq_one_iff_commute]
  simp only [he,Finset.expect_const Finset.univ_nonempty]
  rfl

theorem missing :
    (1/8 : ℝ) ∈ _root_.closure (spectrum pFour) \ spectrum pFour := by
  have he : spectrum pFour = pathValues := by
    ext a
    constructor
    · rintro ⟨_,⟨A,rfl⟩,rfl⟩
      exact ⟨A.G,inferInstance,inferInstance,(pFour_eval A).symm⟩
    rintro ⟨G,hg,hf,rfl⟩
    exact ⟨_,⟨bundle G,rfl⟩,pFour_eval _⟩
  rw [he]
  exact positive_gap

end CommutingGraph
