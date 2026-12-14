import CommutingGraph.Derivatives
import CommutingGraph.Unique

/-! The integer height is exactly the joint Cantor–Bendixson rank. -/
noncomputable section
namespace CommutingGraph
open Subgroup Finset Filter
open scoped Classical BigOperators commutatorElement Topology

lemma profile_start : layer 0 = _root_.closure actual := layer_zero.trans profile_closure.symm

lemma scalar_start (T : Test) : scalarLayer T 0 = _root_.closure (spectrum T) := by
  rw [scalarLayer,layer_zero,Set.image_insert_eq,spectrum_closure]
  rfl

theorem profile_rank {m n : ℕ} (hm : 0 < m) (hn : 0 < n) (A : FG) (k : ℕ) :
    A.law m n ∈ layer k ↔ k ≤ height m n := by
  refine ⟨?_,fun hk => Or.inr ⟨A,m,n,⟨hm,hn,hk⟩,rfl⟩⟩
  rintro (he|⟨B,a,b,hb,h⟩)
  · exact (law_pos A hm hn edgeTest).ne' (congrFun he _ ) |>.elim
  obtain ⟨rfl,rfl⟩ := unique_scales hb.1 hb.2.1 hm hn h
  exact hb.2.2

theorem actual_isolated (A : FG) : A.profile ∉ derivedSet actual := by
  rw [←derivedSet_closure,←profile_start,profile_step]
  have hm := profile_rank (m:=1) (n:=1) (by decide) (by decide) A 1
  rw [FG.law,scale_id] at hm
  simp [hm,height]

theorem law_rational (T : Test) (A : FG) (m n : ℕ) :
    ∃ a b : ℕ, A.law m n T = a / (b:ℝ) := by
  refine ⟨(Finset.univ.filter (holds (⊥ : Subgroup A.G) T.E)).card,
    Fintype.card A.G ^ T.v * (m^T.v * n^T.e),?_⟩
  rw [FG.law,scale,density_count,div_div]
  push_cast
  rfl

theorem scalar_rational (T : Test) {x : ℝ} (hx : x ∈ _root_.closure (spectrum T))
    (hx' : x ≠ 0) : ∃ a b : ℕ, 0 < a ∧ 0 < b ∧ x = a / (b:ℝ) := by
  rw [spectrum_closure] at hx
  obtain ⟨_,⟨A,m,n,_,_,rfl⟩,rfl⟩ := hx.resolve_left hx'
  obtain ⟨a,b,he⟩ := law_rational T A m n
  change A.law m n T ≠ 0 at hx'
  rw [he] at hx'
  exact ⟨a,b,Nat.pos_of_ne_zero (by rintro rfl;simp at hx'),
    Nat.pos_of_ne_zero (by rintro rfl;simp at hx'),he⟩

end CommutingGraph
