import ToleranceClocks.Basin

/-! A tied supporting subfamily has the same optimizer, by strict convexity. -/
noncomputable section
namespace ToleranceClocks
open Finset ToleranceTrees
open scoped Classical

variable {V : Type} [DecidableEq V] {E : Type*} [NormedAddCommGroup E]
  [InnerProductSpace ℝ E]

namespace Basin
variable {p : Basin V E} {r : V → ℝ} {S T : Finset V} {x : E}

lemma same_point (h : S ⊆ T) (e : p.val r S = p.val r T) :
    p.point r S = p.point r T := by
  by_contra ne
  have hp : (0 : ℝ) < 1 / 2 := by norm_num
  have hs : (1 / 2 : ℝ) + 1 / 2 = 1 := by norm_num
  apply (lt_irrefl (p.val r S))
  apply all_lt (p.cv (p.inside r S) (p.inside r T) hp.le hp.le hs)
  intro i hi
  have hh := (p.bill_strict r i).2 (Set.mem_univ _) (Set.mem_univ _) ne hp hp hs
  simp only [smul_eq_mul] at hh
  linarith [p.term r hi,p.term r (upstream h hi)]

def Clean (p : Basin V E) (r : V → ℝ) :=
  ∀ S T, p.val r S = p.val r T → ∀ i ∈ S, i ∉ T → p.val r (S.erase i) = p.val r S

lemma minimal (hp : Clean p r) (S : Finset V) :
    ∃ A ⊆ S, p.val r A = p.val r S ∧ ∀ T, p.val r T = p.val r S → A ⊆ T := by
  let C := S.powerset.filter fun A => p.val r A = p.val r S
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

lemma largest [Fintype V] (hp : Clean p r) (S : Finset V) :
    ∃ A B : Finset V, ∀ T, p.val r T = p.val r S ↔ A ⊆ T ∧ T ⊆ B := by
  obtain ⟨A,_,e,hA⟩ := minimal hp S
  let B := univ.filter fun i => p.bill r (some i) (p.point r A) ≤ p.val r A
  refine ⟨A,B,?_⟩
  intro T
  constructor
  · intro ht
    refine ⟨hA _ ht,?_⟩
    intro i hi
    apply mem_filter.mpr
    refine ⟨mem_univ _,?_⟩
    rw [same_point (hA _ ht) (e.trans ht.symm),e,← ht]
    exact p.term r (active.mpr hi)
  rintro ⟨ha,hb⟩
  rw [← e]
  refine le_antisymm (all_le (p.inside r A) ?_) (p.mono r ha)
  intro j hj
  cases j with
  | none => exact p.term r (ground _)
  | some i => exact (mem_filter.mp (hb (active.mp hj))).2

end Basin

end ToleranceClocks
