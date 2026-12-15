import ExactTuza.Approach

/-! Exchanges sharing a new vertex synchronize two clean rows and force their blocks to agree. -/
noncomputable section
namespace ExactTuza
open Finset ExtremeBalls
open scoped Classical

namespace Sys
variable {ι V : Type} [DecidableEq V] {a b m L : ℕ} {s : Sys ι V a b}
  {i j : ι} {x y : V} {R T : Finset V}

lemma Clean.shared (hi : s.Clean m i) (hj : s.Clean m j) (hb : b ≤ m)
    (hd : b^2*s.D < m^2) (hl : s.Long m)
    (hy : y ∈ s.Q i) {z : V} (hz : z ∈ s.Q j) :
    ∃ x ∈ s.B i, x ∈ s.B j ∧ x ∉ s.banned m ((s.Q i).erase y) ∧
      x ∉ s.banned m ((s.Q j).erase z) := by
  let U := s.banned m ((s.Q i).erase y)
  let T := s.banned m ((s.Q j).erase z)
  have hu : #U < 2*m := hi.banned_size hy hd
  have ht : #T < 2*m := hj.banned_size hz hd
  have hs : ¬ s.B i ⊆ (s.A i \ s.A j) ∪ s.Q j ∪ (U ∪ T) := by
    intro h
    have hc := (card_le_card h).trans ((card_union_le _ _).trans
      (Nat.add_le_add (card_union_le _ _) (card_union_le _ _)))
    rw [s.width _ hj.1] at hc
    have ha := hl i hi.1
    have hk := hi.close hj hb hd
    omega
  obtain ⟨x,hx,hx'⟩ := not_subset.mp hs
  have ha : x ∈ s.A j := by_contra fun e => hx' (mem_union_left _ (mem_union_left _
    (mem_sdiff.mpr ⟨mem_union_left _ hx,e⟩)))
  exact ⟨x,hx,(mem_union.mp ha).resolve_right (fun e => hx'
    (mem_union_left _ (mem_union_right _ e))),fun e =>
      hx' (mem_union_right _ (mem_union_left _ e)),fun e =>
      hx' (mem_union_right _ (mem_union_right _ e))⟩

lemma gain {F G : Finset V} {z : V} (hy : y ∉ G) (hz : z ∉ F) (hx : x ∉ F) :
    #(F ∩ G) < #((insert x (F.erase y)) ∩ (insert x (G.erase z))) := by
  apply card_lt_card
  constructor
  · intro v hv
    obtain ⟨hf,hg⟩ := mem_inter.mp hv
    exact mem_inter.mpr ⟨mem_insert_of_mem (mem_erase.mpr ⟨fun e => hy (e ▸ hg),hf⟩),
      mem_insert_of_mem (mem_erase.mpr ⟨fun e => hz (e ▸ hf),hg⟩)⟩
  intro he
  exact hx (mem_inter.mp (he (mem_inter.mpr ⟨mem_insert_self _ _,mem_insert_self _ _⟩))).1

theorem Clean.common (hi : s.Clean m i) (hj : s.Clean m j)
    (hb : b ≤ m) (hd : b^2*s.D < m^2) (hl : s.Long m) :
    s.A i = s.A j := by
  let P := s.pack m (s.A i) ×ˢ s.pack m (s.A j)
  obtain ⟨⟨k,l⟩,hk,hm⟩ := exists_max_image P (fun z => #(s.Q z.1 ∩ s.Q z.2))
    ⟨(i,j),mem_product.mpr ⟨self_pack hi,self_pack hj⟩⟩
  obtain ⟨hk,hl'⟩ := mem_product.mp hk
  obtain ⟨_,hk,ek⟩ := mem_filter.mp hk
  obtain ⟨_,hl',el⟩ := mem_filter.mp hl'
  change s.Clean m k at hk
  change s.Clean m l at hl'
  have he : #(s.Q k)= #(s.Q l) := (s.width k hk.1).trans (s.width l hl'.1).symm
  by_cases e : s.Q k=s.Q l
  · exact ek.symm.trans ((congrArg s.A (injective hk.1 hl'.1 e)).trans el)
  obtain ⟨y,hy,hy'⟩ := not_subset.mp (show ¬s.Q k ⊆ s.Q l from
    fun h => e (eq_of_subset_of_card_le h he.ge))
  obtain ⟨z,hz,hz'⟩ := not_subset.mp (show ¬s.Q l ⊆ s.Q k from
    fun h => e (eq_of_subset_of_card_le h he.le).symm)
  obtain ⟨x,hx,hx',hu,ht⟩ := hk.shared hl' hb hd hl hy hz
  obtain ⟨k',hk',ek',e₁⟩ := hk.exchange hy hx hu
  obtain ⟨l',hl'',el',e₂⟩ := hl'.exchange hz hx' ht
  have hp : (k',l') ∈ P := mem_product.mpr
    ⟨mem_filter.mpr ⟨hk'.1,hk',e₁.trans ek⟩,mem_filter.mpr ⟨hl''.1,hl'',e₂.trans el⟩⟩
  have hh : #(s.Q k' ∩ s.Q l') ≤ #(s.Q k ∩ s.Q l) := hm _ hp
  rw [ek',el'] at hh
  exact (gain hy' hz' (miss hk.1 hx)).not_ge hh |>.elim

end Sys

end ExactTuza
