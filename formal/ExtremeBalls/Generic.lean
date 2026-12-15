import ExtremeBalls.Nudge

/-! Traces with no accidental positive ties, and no coincident points. Zero values can be split by singleton labels. -/
noncomputable section
namespace ExtremeBalls
open Finset
open scoped Classical RealInnerProductSpace

variable {W E : Type} [NormedAddCommGroup E] {p q : W → E} {S T : Finset W}

def Strong (p : W → E) := Function.Injective p ∧
  ∀ S, 0 < bare p S → ∃ B ⊆ S, bare p B = bare p S ∧ ∀ T, bare p T = bare p S → B ⊆ T

variable [Fintype W] [ProperSpace E]

lemma coincides {i j : W} (h : bare p {i,j} = 0) : p i = p j := by
  obtain ⟨x,hx⟩ := bare_attains p {i,j}
  have hi := dist_le_zero.mp ((hx i (by simp)).trans h.le)
  have hj := dist_le_zero.mp ((hx j (by simp)).trans h.le)
  exact hi.trans hj.symm

omit [Fintype W] [ProperSpace E] in
lemma basis_of_ties
    (hp : ∀ S T, bare q S = bare q T → ∀ i ∈ S, i ∉ T → bare q (S.erase i) = bare q S)
    (S : Finset W) :
    ∃ B ⊆ S, bare q B = bare q S ∧ ∀ T, bare q T = bare q S → B ⊆ T := by
  let C := S.powerset.filter fun A => bare q A = bare q S
  have hh : C.Nonempty := ⟨S,mem_filter.mpr ⟨mem_powerset.mpr Subset.rfl,rfl⟩⟩
  obtain ⟨A,ha,hm⟩ := exists_min_image C Finset.card hh
  obtain ⟨hs,e⟩ := mem_filter.mp ha
  refine ⟨A,mem_powerset.mp hs,e,?_⟩
  intro T ht i hi
  by_contra hn
  have hx := hp A T (e.trans ht.symm) i hi hn
  have he := hm _ (mem_filter.mpr ⟨mem_powerset.mpr
    ((erase_subset i A).trans (mem_powerset.mp hs)),hx.trans e⟩)
  exact (card_lt_card (erase_ssubset hi)).not_ge he

theorem generic [NormedSpace ℝ E] [Nontrivial E] (p : W → E) :
    ∃ q, Preserves p q ∧ Strong q := by
  obtain ⟨q,hp,hq⟩ := refined p
  refine ⟨q,hp,?_,fun S _ => basis_of_ties ?_ S⟩
  · intro i j e
    by_contra hne
    obtain ⟨y,hy⟩ := exists_ne (q i)
    obtain ⟨f,t,hf,ht,_,_,he,hh⟩ := nudge q i y
    have h₀ : bare q {i,j} = 0 := le_antisymm
      (bare_le le_rfl (x:=q j) (by simp [e])) (bare_nonneg _ _)
    have h₁ := hq f hf {i,j} ∅ (h₀.trans (bare_empty _).symm)
    rw [bare_empty] at h₁
    have h₂ := (coincides h₁).trans ((hh j (Ne.symm hne)).trans e.symm)
    rw [h₂,dist_self] at he
    exact (mul_pos ht (dist_pos.mpr hy)).ne he
  intro A T e i hi hn
  refine (bare_mono q (erase_subset i A)).eq_or_lt.resolve_right ?_
  intro hl
  obtain ⟨f,hf,lt,he⟩ := reduce_essential hl hi
  have eq := hq f hf A T e
  have hm : bare f T = bare q T := bare_agree fun j hj => he j (fun e => hn (e ▸ hj))
  exact lt.ne (eq.trans (hm.trans e.symm))

#print axioms generic

end ExtremeBalls
