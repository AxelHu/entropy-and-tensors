import CommutingGraph.Probe

/-! Near a nonzero accumulation point, freeze one pair of integer parameters. -/
noncomputable section
namespace CommutingGraph
open Subgroup Finset Filter
open scoped Classical BigOperators commutatorElement Topology

variable {X : Type*} [TopologicalSpace X] [T2Space X] {φ : Profile → X}
variable {k m n : ℕ} {x : X}

lemma image_closed (h : Probe φ) : IsClosed (φ '' layer 0) := by
  rw [layer_zero,Set.image_insert_eq,←observed_closure h.cont]
  exact isClosed_closure

lemma derived_in_image (h : Probe φ) (k : ℕ) : derivedSet (φ '' layer k) ⊆ φ '' layer 0 := by
  apply (derivedSet_subset_closure _).trans
  refine closure_minimal ?_ (image_closed h)
  rw [layer_zero]
  exact Set.image_mono (layer_le _)

lemma branch_point (h : Probe φ) (hx : x ∈ derivedSet (φ '' layer k)) (hz : x ≠ φ 0) :
    ∃ m n, allowed k m n ∧ x ∈ derivedSet ((φ ∘ scale m n) '' actual) := by
  obtain ⟨D,hD⟩ := localize h (derived_in_image h _ hx) hz
  obtain ⟨u,hu,hl⟩ := mem_closure_iff_ultrafilter.mp (puncture.mp hx)
  let P (a : ℕ × ℕ) (y : X) :=
    allowed k a.1 a.2 ∧ y ∈ (φ ∘ scale a.1 a.2) '' actual \ {x}
  have he : ∀ᶠ y in u, ∃ a ∈ Set.Iic (D,D), P a y := by
    filter_upwards [show ∀ᶠ y in u, y ∈ φ '' layer k \ {x} from hu,hD.filter_mono hl]
      with y hy hd
    obtain ⟨⟨w,hw,hwy⟩,hn⟩ := hy
    rcases hw with rfl|⟨A,m,n,ha,rfl⟩
    · exact (hd.1 hwy.symm).elim
    have hb := hd.2 A m n ha.1 ha.2.1 hwy
    exact ⟨(m,n),⟨(Nat.le_mul_of_pos_right m ha.2.1).trans hb,
      (Nat.le_mul_of_pos_left n ha.1).trans hb⟩,ha,⟨_,⟨A,rfl⟩,hwy⟩,hn⟩
  obtain ⟨⟨m,n⟩,_,hs⟩ := (Ultrafilter.eventually_exists_mem_iff
    (Set.finite_Iic (D,D)) (P:=P)).mp he
  obtain ⟨_,ha,_⟩ := hs.exists
  exact ⟨m,n,ha,puncture.mpr (mem_closure_iff_ultrafilter.mpr ⟨u,hs.mono fun _ he => he.2,hl⟩)⟩

omit [TopologicalSpace X] [T2Space X] in
lemma branch_le (φ : Profile → X) (ha : allowed k m n) :
    (φ ∘ scale m n) '' actual ⊆ φ '' layer k := by
  rintro _ ⟨_,⟨A,rfl⟩,rfl⟩
  exact ⟨_,Or.inr ⟨A,m,n,ha,rfl⟩,rfl⟩

lemma scale_zero (m n : ℕ) : scale m n 0 = 0 := by ext;simp [scale]

lemma branch_derived (h : Probe φ) (ha : allowed k m n) :
    derivedSet ((φ ∘ scale m n) '' actual) = insert (φ 0) ((φ ∘ scale m n) '' proper) := by
  rw [observed_derived (h.cont.comp (scale_continuous _ _))
    (scale_separator h.separates ha.1 ha.2.1),Function.comp_apply,scale_zero]

end CommutingGraph
