import ToleranceClocks.Drop
import ToleranceClocks.Unique

/-! Minimizing ties in a small box forces each level to have a unique minimal support. -/
noncomputable section
namespace ToleranceClocks
open Finset ToleranceTrees
open scoped Classical

variable {V : Type} [DecidableEq V] {E : Type*} [NormedAddCommGroup E]
  [InnerProductSpace ℝ E]

namespace Basin
variable {p : Basin V E} {r : V → ℝ} {S T : Finset V} {x : E}

def valid (r : V → ℝ) := ∀ i, 1 < r i ∧ r i < 2

variable [Fintype V]

def ties (p : Basin V E) (r : V → ℝ) :=
  univ.filter fun z : Finset V × Finset V => p.val r z.1 = p.val r z.2

lemma remains (p : Basin V E) {r : V → ℝ} (hr : valid r) (i : V) :
    ∃ b : ℝ, 0 < b ∧ valid (raise r i b) ∧ p.ties (raise r i b) ⊆ p.ties r := by
  let F := univ.filter fun z : Finset V × Finset V => p.val r z.1 < p.val r z.2
  obtain ⟨ε,hε,he⟩ := margin F (fun z => p.val r z.2 - p.val r z.1)
    (fun z hz => sub_pos.mpr (mem_filter.mp hz).2)
  let b := min ε ((2-r i)/2)
  have hb : 0 < b := lt_min hε (half_pos (sub_pos.mpr (hr i).2))
  have hv : valid (raise r i b) := by
    intro j
    by_cases h : j = i
    · subst j
      simp [raise]
      have ht := min_le_right ε ((2-r i)/2)
      change b ≤ _ at ht
      constructor <;> linarith [(hr i).1,(hr i).2]
    simpa only [raise,if_neg h] using hr j
  have hm (S T) (h : p.val r S < p.val r T) :
      p.val (raise r i b) S < p.val (raise r i b) T := by
    have hh : b < p.val r T - p.val r S := lt_of_le_of_lt (min_le_left _ _)
      (he (S,T) (mem_filter.mpr ⟨mem_univ _,h⟩))
    linarith [(p.bounds r S i hb.le).2,(p.bounds r T i hb.le).1]
  refine ⟨b,hb,hv,?_⟩
  rintro ⟨S,T⟩ hz
  have e : p.val (raise r i b) S = p.val (raise r i b) T := (mem_filter.mp hz).2
  refine mem_filter.mpr ⟨mem_univ _,?_⟩
  exact le_antisymm (le_of_not_gt fun h => (hm T S h).ne e.symm)
    (le_of_not_gt fun h => (hm S T h).ne e)

lemma clean_choice (p : Basin V E) : ∃ r, valid r ∧ Clean p r := by
  let P (n : ℕ) := ∃ r : V → ℝ, valid r ∧ #(p.ties r) = n
  have h : ∃ n, P n := ⟨_,fun _ => 3/2,by intro; norm_num,rfl⟩
  obtain ⟨r,hr,eq⟩ := Nat.find_spec h
  refine ⟨r,hr,?_⟩
  intro S T e i hi hn
  have le := p.mono r (show S.erase i ⊆ S from erase_subset _ _)
  apply le.eq_or_lt.resolve_right
  intro hlt
  obtain ⟨b,hb,hv,hb'⟩ := p.remains hr i
  have ht := drop hlt hb
  have hs : p.ties (raise r i b) ⊂ p.ties r := by
    refine ⟨hb',?_⟩
    intro sub
    have hh : (S,T) ∈ p.ties r := mem_filter.mpr ⟨mem_univ _,e⟩
    have ee : p.val (raise r i b) S = p.val (raise r i b) T := (mem_filter.mp (sub hh)).2
    rw [unchanged hn,← e] at ee
    exact ht.ne ee
  have hh : P #(p.ties (raise r i b)) := ⟨_,hv,rfl⟩
  exact (Nat.find_min' h hh).not_gt ((card_lt_card hs).trans_eq eq)

#print axioms clean_choice

end Basin

end ToleranceClocks
