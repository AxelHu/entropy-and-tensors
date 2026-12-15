import SteinerMatching.Uncross

/-! Tight neighbors in every priced side and compatibility of oriented cuts. -/
noncomputable section
open Finset
namespace SteinerMatching.Dual
set_option maxHeartbeats 1000000
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
local notation "k" => (Fintype.card ι : ℝ)

def near (i : ι) (s : Finset ι) : Finset ι := if i∈s then s else sᶜ

@[simp] lemma near_self (i : ι) (s : Finset ι) : i ∈ near i s := by
  by_cases hi : i∈s <;> simp [near,hi]

lemma near_iff (s : Finset ι) (i j : ι) : j∈near i s ↔ sep s i j = 0 := by
  by_cases hi : i∈s <;> by_cases hj : j∈s <;> simp [near,sep,hi,hj]

lemma compare_near {s t : Finset ι} {i j : ι} (hs : j ∉ near i s) (ht : j ∉ near i t)
    (h : s ⊆ t ∨ t ⊆ s ∨ Disjoint s t) :
    near i s ⊆ near i t ∨ near i t ⊆ near i s := by
  by_cases h₁ : i∈s <;> by_cases h₂ : i∈t <;> simp only [near,h₁,h₂,
    if_true,if_false,mem_compl,not_not] at hs ht ⊢
  · rcases h with h|h|h
    · exact Or.inl h
    · exact Or.inr h
    exact False.elim (disjoint_left.mp h h₁ h₂)
  · rcases h with h|h|h
    · exact False.elim (h₂ (h h₁))
    · exact False.elim (hs (h ht))
    exact Or.inl fun x hx => mem_compl.mpr (disjoint_left.mp h hx)
  · rcases h with h|h|h
    · exact False.elim (ht (h hs))
    · exact False.elim (h₁ (h h₂))
    exact Or.inr fun x hx => mem_compl.mpr (disjoint_left.mp h.symm hx)
  rcases h with h|h|h
  · exact Or.inr fun x hx => mem_compl.mpr (mt (fun ha => h ha) (mem_compl.mp hx))
  · exact Or.inl fun x hx => mem_compl.mpr (mt (fun ha => h ha) (mem_compl.mp hx))
  exact False.elim (disjoint_left.mp h hs ht)

variable {D : Matrix ι} {p : Point ι} (a : Opt D p)
include a

lemma Opt.tight (sym : ∀ i j, D i j=D j i) (i : ι) :
    ∃ l, i≠l ∧ D i l=edge i l p := by
  by_contra! hn
  apply a.reject (legal_neg p i)
  · intro x y hxy he
    by_cases hu : i=x
    · subst x; exact False.elim (hn y hxy he)
    by_cases hv : i=y
    · subst y;rw [sym,edge_comm] at he
      exact False.elim (hn x (Ne.symm hxy) he)
    simp [hu,hv]
  left;simp

lemma Opt.tight_side (sym : ∀ i j, D i j=D j i) (i : ι) {s : Finset ι}
    (hs : 0 < p.2 s) : ∃ l, i≠l ∧ D i l=edge i l p ∧ l∈near i s := by
  by_contra! hn
  apply a.reject ((legal_neg p i).add (a.remove hs))
  · intro x y hxy he
    by_cases hu : i=x
    · subst x
      have hx := hn y hxy he
      rw [near_iff] at hx
      simp only [map_add,map_neg,vertex_edge,cut_edge,if_neg hxy]
      unfold sep at hx ⊢;split_ifs at * <;> norm_num at *
    by_cases hv : i=y
    · subst y;rw [sym,edge_comm] at he
      have hx := hn x (Ne.symm hxy) he
      rw [near_iff] at hx
      rw [edge_comm]
      simp only [map_add,map_neg,vertex_edge,cut_edge,if_neg hu]
      unfold sep at hx ⊢;split_ifs at * <;> norm_num at *
    simpa [hu,hv] using sep_nonneg s x y
  have hp : 0 < s.card := by have := a.large hs;omega
  exact Or.inr ⟨by simp,Or.inl (by simp [size,hp])⟩

lemma Opt.deep (sym : ∀ i j, D i j=D j i) (i j : ι) :
    ∃ l, i≠l ∧ D i l=edge i l p ∧ ∀ s, 0 < p.2 s → j∉near i s → l∈near i s := by
  classical
  let F := univ.filter fun s => 0 < p.2 s ∧ j∉near i s
  by_cases hn : F.Nonempty
  · obtain ⟨s,hs,hm⟩ := exists_min_image F (fun s => (near i s).card) hn
    obtain ⟨hp,hj⟩ := (mem_filter.mp hs).2
    obtain ⟨l,hne,ht,hl⟩ := a.tight_side sym i hp
    refine ⟨l,hne,ht,fun u hu hx => ?_⟩
    rcases compare_near hj hx (a.laminar hp hu) with h|h
    · exact h hl
    have hsz := hm u (mem_filter.mpr ⟨mem_univ _,hu,hx⟩)
    rw [eq_of_subset_of_card_le h hsz];exact hl
  obtain ⟨l,hne,ht⟩ := a.tight sym i
  exact ⟨l,hne,ht,fun s hs hj => False.elim (hn ⟨s,mem_filter.mpr ⟨mem_univ _,hs,hj⟩⟩)⟩

end SteinerMatching.Dual
