import SteinerMatching.Steps

/-! Uncrossing by a linear move, with small sides chosen canonically up to ties. -/
noncomputable section
open Finset
namespace SteinerMatching.Dual
set_option maxHeartbeats 1000000
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
local notation "k" => (Fintype.card ι : ℝ)

variable {D : Matrix ι} {p : Point ι} {s t u w : Finset ι} (a : Opt D p)
include a

lemma Opt.orientation (he : Even (Fintype.card ι)) (hs : 0 < p.2 s) :
    s.card ≤ sᶜ.card := by
  by_contra! h
  apply a.reject ((legal_cut p (odd_compl he (a.priced hs))).add (a.remove hs))
  · intro i j _ _
    simp [sep]
  have hc : size (sᶜ) < size s := by unfold size;exact_mod_cast h
  exact Or.inr ⟨by simp,Or.inl (by simp;linarith)⟩

lemma Opt.large (hs : 0 < p.2 s) : 3 ≤ s.card := by
  by_contra! h
  have ho := a.priced hs
  rw [Nat.odd_iff] at ho
  obtain ⟨x,rfl⟩ := card_eq_one.mp (show s.card=1 by omega)
  apply a.reject ((legal_neg p x).add (a.remove hs))
  · intro i j hij _
    simp only [map_add,map_neg,vertex_edge,cut_edge,sep,mem_singleton]
    by_cases hi : x=i
    · subst x;simp [hij,Ne.symm hij]
    by_cases hj : x=j
    · subst x;simp [hij,Ne.symm hij]
    simp [hi,hj,Ne.symm hi,Ne.symm hj]
  exact Or.inr ⟨by simp,Or.inl (by simp [size])⟩

lemma Opt.exchange (hs : 0 < p.2 s) (ht : 0 < p.2 t) (hu : Odd u.card) (hw : Odd w.card)
    (he : ∀ i j, sep u i j+sep w i j ≤ sep s i j+sep t i j)
    (hl : size u+size w < size s+size t ∨
      size u+size w ≤ size s+size t ∧ load u+load w < load s+load t) : False := by
  apply a.reject ((((legal_cut p hu).add (legal_cut p hw)).add (a.remove hs)).add (a.remove ht))
  · intro i j _ _
    simp only [map_add,map_neg,cut_edge];linarith only [he i j]
  refine Or.inr ⟨by simp,?_⟩
  simp only [map_add,map_neg,cut_penalty]
  rcases hl with h|⟨h,k'⟩
  · exact Or.inl (by linarith)
  exact Or.inr ⟨by linarith,by linarith⟩

lemma Opt.laminar (hs : 0 < p.2 s) (ht : 0 < p.2 t) :
    s ⊆ t ∨ t ⊆ s ∨ Disjoint s t := by
  by_contra! h
  obtain ⟨hn,hj,hx⟩ := h
  have ho := a.priced hs
  have ho' := a.priced ht
  rw [Nat.odd_iff] at ho ho'
  by_cases hi : Odd (s∩t).card
  · have hcard := card_union_add_card_inter s t
    have he : Odd (s∪t).card := by rw [Nat.odd_iff] at hi ⊢; omega
    apply a.exchange hs ht he hi
    · intro i j
      simp only [sep,mem_union,mem_inter]
      by_cases h₁ : i∈s <;> by_cases h₂ : i∈t <;> by_cases h₃ : j∈s <;> by_cases h₄ : j∈t <;>
        norm_num [h₁,h₂,h₃,h₄]
    have hi' : size (s∩t) < size s := by
      unfold size
      exact_mod_cast card_lt_card (Finset.ssubset_iff_subset_ne.mpr
        ⟨inter_subset_left,mt inter_eq_left.mp hn⟩)
    have ht' : size (s∩t) < size t := by
      unfold size
      exact_mod_cast card_lt_card (Finset.ssubset_iff_subset_ne.mpr
        ⟨inter_subset_right,mt inter_eq_right.mp hj⟩)
    have hu : size (s∪t)+size (s∩t) = size s+size t := by unfold size;exact_mod_cast hcard
    refine Or.inr ⟨hu.le,?_⟩
    unfold load
    rw [show size (s∪t)=size s+size t-size (s∩t) by linarith only [hu]]
    linarith only [mul_pos (sub_pos.mpr hi') (sub_pos.mpr ht')]
  have h₁ := card_sdiff_add_card_inter s t
  have h₂ := card_sdiff_add_card_inter t s
  rw [inter_comm t s] at h₂
  obtain ⟨i,hi₁,hi₂⟩ := not_disjoint_iff.mp hx
  have h₃ : 0 < (s∩t).card := card_pos.mpr ⟨i,mem_inter.mpr ⟨hi₁,hi₂⟩⟩
  rw [Nat.odd_iff] at hi
  apply a.exchange hs ht (u:=s\t) (w:=t\s) (by rw [Nat.odd_iff];omega) (by rw [Nat.odd_iff];omega)
  · intro i j
    simp only [sep,mem_sdiff]
    by_cases hj₁ : i∈s <;> by_cases hj₂ : i∈t <;> by_cases hj₃ : j∈s <;> by_cases hj₄ : j∈t <;>
      norm_num [hj₁,hj₂,hj₃,hj₄]
  left
  unfold size
  norm_cast
  omega

end SteinerMatching.Dual
