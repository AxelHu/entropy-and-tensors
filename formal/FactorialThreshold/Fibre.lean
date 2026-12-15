import FactorialThreshold.Binomial
import FactorialThreshold.Slab

noncomputable section
namespace FactorialThreshold
open Finset Function Module ExteriorSieve
open scoped Classical

variable {K V W : Type} [Field K] [AddCommGroup V] [Module K V]
  [AddCommGroup W] [Module K W] {h : ℕ}

variable [FiniteDimensional K V] {r : ℕ}
  {s t : Finset (Submodule K V)} {A B H S : Submodule K V}

variable {u b g : ℕ} {Y : Submodule K S}

lemma height_map (Y : Submodule K S) :
    cod (Y.map S.subtype) = cod S + cod Y := by
  have := cod_add Y
  have := cod_add S
  have he := cod_add (Y.map S.subtype)
  rw [Submodule.finrank_map_subtype_eq] at he
  omega

lemma max_spread (hS : cod S = u) (hr : cod Y = r)
    (ht : ∀ H ∈ t, cut S H = Y) :
    width t ≤ r + u := by
  have h1 : Y.map S.subtype ≤ common t := by
    refine le_iInf fun H => le_iInf fun h => ?_
    rw [←ht H h,cut_sub]
    exact inf_le_right
  have h2 := cod_antitone h1
  rw [height_map,hS,hr,add_comm] at h2
  exact h2

lemma fibre_step (hr : uniform t r) (ht : t.Nonempty) (hH : cod H = r)
    (hu : width (insert H t) ≤ r + u) (h : ℕ) :
    volume t (h+1) + (width (insert H t)-width t)*(r-u).choose h ≤
    volume (insert H t) (h+1) := by
  let d := cod (H ⊔ common t)
  have hd : width (insert H t) + d = r + width t := by
    rw [width, common_insert]
    unfold d
    rw [cod_lattice,hH]
    rfl
  have hw := width_at_least hr ht
  have h1 : d ≤ r := (cod_antitone le_sup_left).trans hH.le
  have h2 := choose_difference h1 h
  have h3 := Nat.mul_le_mul_left (r-d) (Nat.choose_le_choose h (show r-u ≤ d by omega))
  have h4 := price t H h
  rw [hH] at h4
  change _ + _ ≤ _ + d.choose (h+1) at h4
  rw [show width (insert H t)-width t = r-d by omega]
  omega

lemma fibre_greedy (hS : cod S = u) (hr : cod Y = r)
    (hU : uniform s r) (he : ∀ H ∈ s, cut S H = Y) (hn : s.Nonempty)
    (g h : ℕ) :
    ∃ t ⊆ s, t.Nonempty ∧ r+(t.card-1)*g ≤ width t ∧
      r.choose (h+1)+(width t-r)*(r-u).choose h ≤ volume t (h+1) ∧
      ∀ H ∈ s, width (insert H t) ≤ width t + g := by
  let ok := fun t : Finset (Submodule K V) => t.Nonempty ∧ r+(t.card-1)*g ≤ width t ∧
    r.choose (h+1)+(width t-r)*(r-u).choose h ≤ volume t (h+1)
  let U := s.powerset.filter ok
  have hn' : U.Nonempty := by
    obtain ⟨H,hH⟩ := hn
    have hw : width ({H} : Finset _) = r := by simp [width,common,hU H hH]
    have hv : volume ({H} : Finset _) (h+1) = r.choose (h+1) := by
      have heq : bands {H} (h+1) = strip H (h+1) := by
        apply le_antisymm
        · exact iSup_le fun A => iSup_le fun h => le_of_eq (by rw [mem_singleton.mp h])
        exact le_iSup_of_le H (le_iSup_of_le (mem_singleton_self H) le_rfl)
      rw [volume,heq,rank_strip,hU H hH]
    exact ⟨{H},mem_filter.mpr ⟨mem_powerset.mpr (singleton_subset_iff.mpr hH),
      singleton_nonempty _,by simp [hw],by simp [hw,hv]⟩⟩
  obtain ⟨t,ht,hmax⟩ := exists_max_image U width hn'
  obtain ⟨ha,hn,hb,hv⟩ := mem_filter.mp ht
  have hts := mem_powerset.mp ha
  refine ⟨t,hts,hn,hb,hv,?_⟩
  intro H hH
  by_contra! hl
  have hsub : insert H t ⊆ s := insert_subset hH hts
  have ht' : H ∉ t := by intro h0;rw [insert_eq_of_mem h0] at hl;omega
  have htU : uniform t r := fun _ x => hU _ (hts x)
  have hc := max_spread hS hr (t := insert H t) (fun _ x => he _ (hsub x))
  have hy := fibre_step htU hn (hU H hH) hc h
  have hb' : r+((insert H t).card-1)*g ≤ width (insert H t) := by
    rw [card_insert_of_notMem ht',Nat.add_sub_cancel]
    have hh : (t.card-1)*g+g=t.card*g := by
      rw [← Nat.succ_mul,Nat.succ_eq_add_one,Nat.sub_add_cancel (card_pos.mpr hn)]
    omega
  have hv' : r.choose (h+1)+(width (insert H t)-r)*(r-u).choose h ≤ volume (insert H t) (h+1) := by
    have hh := width_at_least htU hn
    rw [show width (insert H t)-r = (width t-r)+(width (insert H t)-width t) by omega,
      add_mul,←add_assoc]
    exact (Nat.add_le_add_right hv _).trans hy
  have hmax' := hmax (insert H t) (mem_filter.mpr ⟨mem_powerset.mpr hsub,
    insert_nonempty ..,hb',hv'⟩)
  omega


end FactorialThreshold
end
