import CommutingGraph.Packing

/-! Centralize one maximal row and one representative for each of its entries. -/
noncomputable section
namespace CommutingGraph
open Subgroup Finset
open scoped Classical BigOperators

variable {H : Type*} [Group H]

open scoped commutatorElement
variable [Fintype H]

variable {A B : Subgroup H} {x u v : H}

lemma row_index (x : H) :
    (rowSet ⊤ x).card = (centralizer {x}).index := by
  have hc := chance_mul x
  rw [chance,←central_count,div_mul_eq_mul_div,div_eq_iff (size_pos _).ne',one_mul] at hc
  have hf : 0 < ((fixedRow ⊤ x).card:ℝ) :=
    Nat.cast_pos.mpr (Finset.card_pos.mpr ⟨1,fixed_one _ _⟩)
  exact Nat.cast_injective (R:=ℝ) (mul_left_cancel₀ hf.ne' ((row_size ⊤ x).symm.trans hc.symm))

omit [Fintype H] in
lemma tail_comm (x : H) (h : Commute u v) : ⁅x*u,v⁆ = ⁅x,v⁆ := by
  simp only [commutatorElement_def,mul_inv_rev]
  rw [mul_assoc x u v,h.eq]
  group

omit [Fintype H] in
lemma head_comm (h₁ : Commute u x) (h₂ : Commute v x) :
    ⁅x*u,v⁆ = ⁅u,v⁆ := by
  rw [←h₁.eq,tail_comm _ h₂.symm]

lemma pivot (hB : B ≤ A) (hx : x ∈ A) (hx' : x ∈ centralizer (B : Set H))
    (hm : ∀ z ∈ A, (rowSet A z).card ≤ (rowSet A x).card)
    (hs : ∀ t ∈ rowSet A x, ∃ y ∈ A, y ∈ centralizer (B : Set H) ∧ ⁅x,y⁆ = t) :
    Two B := by
  apply commutator_eq_bot_iff_le_centralizer.mpr
  apply commutator_le.mpr
  intro u hu v hv
  have he : rowSet A x = rowSet A (x*u) := by
    refine Finset.eq_of_subset_of_card_le ?_ (hm _ (A.mul_mem hx (hB hu)))
    intro z hz
    obtain ⟨y,hy,hc,hr⟩ := hs z hz
    exact Finset.mem_image.mpr ⟨y,cells_mem.mpr hy,
      (tail_comm x (mem_centralizer_iff.mp hc _ hu)).trans hr⟩
  have hw : ⁅u,v⁆ ∈ rowSet A x := by
    rw [he,←head_comm (mem_centralizer_iff.mp hx' _ hu) (mem_centralizer_iff.mp hx' _ hv)]
    exact Finset.mem_image.mpr ⟨v,cells_mem.mpr (hB hv),rfl⟩
  obtain ⟨y,_,hy,hr⟩ := hs _ hw
  exact hr ▸ commutator_le_self _ (pair_mem hx' hy)

end CommutingGraph
