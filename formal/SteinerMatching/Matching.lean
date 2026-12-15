import SteinerMatching.Rebuild

/-! The complete odd-cut certificate, from Tutte's theorem by induction on the
number of sites. No perfect-matching polytope or linear duality assumption. -/
noncomputable section
open Finset
namespace SteinerMatching.Dual
set_option maxHeartbeats 1000000
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
local notation "k" => (Fintype.card ι : ℝ)

variable {D : Matrix ι} {p : Point ι} {S : Finset ι}

lemma Opt.triple (a : Opt D p) (sym : ∀ i j, D i j=D j i) (hs : 0 < p.2 S)
    (ht : S.card=3) {i j : ι} (hi : i ∈ S) (hj : j ∈ S) (hn : i≠j) :
    D i j = p.1 i+p.1 j := by
  have hm : ∀ t, 0 < p.2 t → t⊆S → S⊆t := by
    intro t h ht'
    have he := eq_of_subset_of_card_le ht' (ht.le.trans (a.large h))
    exact he.ge
  have hsub : ({i,j} : Finset ι) ⊆ S := by
    intro z hz;rw [mem_insert,mem_singleton] at hz;rcases hz with rfl|rfl <;> assumption
  have hcard : ({i,j} : Finset ι).card=2 := by simp [hn]
  have he : 0 < (S \ {i,j}).card := by rw [card_sdiff_of_subset hsub,ht,hcard];norm_num
  obtain ⟨v,hv⟩ := card_pos.mp he
  obtain ⟨hv',hnv⟩ := mem_sdiff.mp hv
  have hij : ({i,j} : Finset ι)=S.erase v := by
    apply eq_of_subset_of_card_le
    · intro x hx
      exact mem_erase.mpr ⟨fun e => hnv (e ▸ hx),hsub hx⟩
    rw [hcard,card_erase_of_mem hv',ht]
  obtain ⟨σ,hσ⟩ := a.critical sym hs hm hv'
  let x : S.erase v := ⟨i,by rw [← hij];simp⟩
  have hmem : (σ.mate x).val ∈ ({i,j} : Finset ι) := hij.ge (σ.mate x).property
  rw [mem_insert,mem_singleton] at hmem
  have hj' : (σ.mate x).val = j := hmem.resolve_left (fun h => σ.ne x (Subtype.ext h.symm))
  have h := hσ x
  rw [hj'] at h
  exact h

lemma Opt.smaller (a : Opt D p) (he : Even (Fintype.card ι)) (hs : 0 < p.2 S) :
    2 ≤ Fintype.card (Smaller S) ∧ Fintype.card (Smaller S) < Fintype.card ι ∧
      Even (Fintype.card (Smaller S)) := by
  have hl := a.large hs
  have hw := a.orientation he hs
  have ho := odd_compl he (a.priced hs)
  rw [Nat.odd_iff] at ho
  rw [Fintype.card_option,Fintype.card_coe,Nat.even_iff]
  have h₀ := card_le_univ S
  rw [card_compl] at hw ho ⊢
  omega

theorem certificate (D : Matrix ι) (sym : ∀ i j, D i j=D j i)
    (he : Even (Fintype.card ι)) (hk : 2 ≤ Fintype.card ι) :
    ∃ p, Opt D p ∧ ∃ σ : Partner ι, 2*expense p ≤ ∑ i, D i (σ.mate i) := by
  classical
  induction n : Fintype.card ι using Nat.strong_induction_on generalizing ι with
  | h n ih =>
    obtain ⟨p,a⟩ := optimal D he hk
    refine ⟨p,a,?_⟩
    let C := univ.filter fun S => 0 < p.2 S
    by_cases hc : C.Nonempty
    · obtain ⟨S,hS,hmin⟩ := exists_min_image C card hc
      have hs := (mem_filter.mp hS).2
      have hm : ∀ t, 0 < p.2 t → t⊆S → S⊆t := by
        intro t h hsub
        exact (eq_of_subset_of_card_le hsub (hmin t (mem_filter.mpr ⟨mem_univ _,h⟩))).ge
      obtain ⟨hu,ht,hv⟩ := a.smaller he hs
      apply a.rebuild sym hs hm
      intro d' hsym
      exact ih _ (ht.trans_eq n) d' hsym hv hu rfl
    apply a.free sym he
    intro s
    exact le_antisymm (not_lt.mp fun hp => hc ⟨s,mem_filter.mpr ⟨mem_univ _,hp⟩⟩) (a.pos s)

end SteinerMatching.Dual
