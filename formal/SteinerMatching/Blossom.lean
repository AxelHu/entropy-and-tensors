import SteinerMatching.BlockCost
import SteinerMatching.Uncross

/-! Priced odd sides are factor-critical for tight edges. Minimal sides have no
internal separation, so a tight matching there costs exactly the vertex sum. -/
noncomputable section
open Finset
namespace SteinerMatching.Dual
set_option maxHeartbeats 1000000
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
local notation "k" => (Fintype.card ι : ℝ)

variable {D : Matrix ι} {p : Point ι} {S : Finset ι} {v : ι}
variable (a : Opt D p)
include a
lemma Opt.full (sym : ∀ i j, D i j=D j i) (he : Even (Fintype.card ι)) :
    ∃ σ : Partner ι, ∀ i, D i (σ.mate i) = edge i (σ.mate i) p := by
  obtain ⟨σ,hσ⟩ := tight_matching (p:=p) (B:=univ) sym (by simpa) (by
    intro U C h
    apply a.reject h.legal
    · intro i j hn ht
      simpa [sep] using h.allows sym hn ht
    exact Or.inl (lt_of_le_of_lt h.gain (by norm_num)))
  let f := fun i => (σ.mate ⟨i,mem_univ _⟩).val
  refine ⟨⟨f,fun i => ?_,fun i he => σ.ne ⟨i,mem_univ _⟩ (Subtype.ext he)⟩,
    fun i => hσ ⟨i,mem_univ _⟩⟩
  exact congrArg Subtype.val (σ.invol ⟨i,mem_univ _⟩)

lemma Opt.blossom (sym : ∀ i j, D i j=D j i) (hs : 0 < p.2 S) (hv : v∈S) :
    ∃ σ : Partner (S.erase v), ∀ i : S.erase v,
      D i (σ.mate i) = edge i.val (σ.mate i).val p := by
  have ho := a.priced hs
  have he : Even (S.erase v).card := by
    rw [Nat.odd_iff] at ho
    rw [Nat.even_iff,card_erase_of_mem hv];omega
  apply tight_matching sym he
  intro U C h
  apply a.reject ((h.legal.add (legal_vertex p v)).add (a.remove hs))
  · intro i j hn ht
    have hb := h.allows sym hn ht
    have hh : sep (S.erase v) i j ≤ (if v=i then 1 else 0)+(if v=j then 1 else 0)+
        sep S i j := by
      by_cases hi : v=i
      · rw [if_pos hi,if_neg (show v≠j by rwa [hi])]
        linarith only [sep_le (S.erase v) i j,sep_nonneg S i j]
      by_cases hj : v=j
      · rw [if_neg hi,if_pos hj]
        linarith only [sep_le (S.erase v) i j,sep_nonneg S i j]
      simp [sep,hi,hj,Ne.symm hi,Ne.symm hj]
    simp only [map_add,map_neg,vertex_edge,cut_edge]
    linarith only [hb,hh]
  have hh : size (S.erase v) < size S := by
    unfold size;exact_mod_cast card_lt_card (erase_ssubset hv)
  simp only [map_add,map_neg,vertex_expense,cut_expense,vertex_penalty,cut_penalty]
  exact Or.inr ⟨by linarith only [h.gain], Or.inl (by linarith only [hh,h.cost])⟩

lemma Opt.no_internal (hs : 0 < p.2 S)
    (hm : ∀ T, 0 < p.2 T → T⊆S → S⊆T) {i j : ι} (hi : i∈S) (hj : j∈S) :
    price p.2 i j = 0 := by
  refine sum_eq_zero fun t _ => ?_
  rcases (a.pos t).eq_or_lt with ht|ht
  · simp [← ht]
  rcases a.laminar hs ht with h|h|h
  · simp [sep,h hi,h hj]
  · have he := hm t ht h
    simp [sep,he hi,he hj]
  simp [sep,disjoint_left.mp h hi,disjoint_left.mp h hj]

lemma Opt.critical (sym : ∀ i j, D i j=D j i) (hs : 0 < p.2 S)
    (hm : ∀ T, 0 < p.2 T → T⊆S → S⊆T) (hv : v∈S) :
    ∃ σ : Partner (S.erase v), ∀ i : S.erase v,
      D i (σ.mate i) = p.1 i+p.1 (σ.mate i) := by
  obtain ⟨σ,hσ⟩ := a.blossom sym hs hv
  refine ⟨σ,fun i => ?_⟩
  rw [hσ,edge_val,a.no_internal hs hm (mem_erase.mp i.property).2
     (mem_erase.mp (σ.mate i).property).2,sub_zero]

end SteinerMatching.Dual
