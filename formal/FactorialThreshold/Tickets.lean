import FactorialThreshold.Fibre

noncomputable section
namespace FactorialThreshold
open Finset Function Module ExteriorSieve
open scoped Classical

variable {K V W : Type} [Field K] [AddCommGroup V] [Module K V]
  [AddCommGroup W] [Module K W] {h : ℕ}

variable [FiniteDimensional K V] {r : ℕ}
  {s t : Finset (Submodule K V)} {A B H S : Submodule K V}

variable [Finite K] {u g : ℕ} {Y : Submodule K S}

/-- One ticket carries a small set of lifts witnessing the gain from
a large fibre. The width increment b is measured in ordinary dimensions. -/
def Ticket (S : Submodule K V) (s : Finset (Submodule K V)) (r u g h b : ℕ)
    (Y : Submodule K S) :=
  ∃ t ⊆ s, t.Nonempty ∧ (∀ H ∈ t, cut S H = Y) ∧
      t.card ≤ 1+u/g ∧
      r.choose (h+1)+b*(r-u).choose h ≤ volume t (h+1)

lemma ticket (hS : cod S = u) (hr : uniform s r) (hc : ∀ H ∈ s, H ⊔ S = ⊤)
    (hY : Y ∈ reduced S s) (hg : 0 < g) (hu : u ≤ r) (hp : 0 < r) (h : ℕ) :
    ∃ b ≤ u, Ticket S s r u g h b Y ∧
      (s.filter fun H => cut S H = Y).card ≤ Nat.card K ^ ((b+4*g+1)*r) := by
  let F := s.filter fun H => cut S H = Y
  have hYr : cod Y = r := uniform_cut hr hc Y hY
  have he : ∀ H ∈ F, cut S H = Y := fun _ hx => (mem_filter.mp hx).2
  have hs : F ⊆ s := filter_subset ..
  have hn : F.Nonempty := by
    obtain ⟨H,hH,hee⟩ := mem_image.mp hY
    exact ⟨H,mem_filter.mpr ⟨hH,hee⟩⟩
  have hr' : uniform F r := fun _ h => hr _ (hs h)
  obtain ⟨t,ht,htn,hw,hv,ha⟩ := fibre_greedy hS hYr hr' he hn g h
  have hte := fun H hH => he H (ht hH)
  have h1 := max_spread hS hYr hte
  have h2 : t.card-1 ≤ u/g := (Nat.le_div_iff_mul_le hg).mpr (by omega)
  refine ⟨width t-r,by omega,⟨t,ht.trans hs,htn,hte,by omega,hv⟩,?_⟩
  let R := common t
  let Z := Y.map S.subtype
  have hz (H) (hH : H ∈ F) : Z ≤ H := by
    unfold Z
    rw [←he H hH,cut_sub]
    exact inf_le_right
  have hz' : Z ≤ R := le_iInf fun A => le_iInf fun hA => hz A (ht hA)
  have hz'' : cod Z ≤ cod R + u := by
    have hw0 : r ≤ cod R := width_at_least (s := t) (fun _ h => hr' _ (ht h)) htn
    unfold Z
    rw [height_map,hS,hYr]
    omega
  have ha' (H) (hH : H ∈ F) : cod (R ⊓ H) ≤ cod R + g := by
    rw [inf_comm]
    exact (show cod (H ⊓ common t) ≤ cod R + g by
      simpa only [width,common_insert] using ha H hH)
  have hl := locator hr' R Z hz' hz ha' hz'' (b := width t-r) (by change width t ≤ _;omega)
  exact hl.trans (Nat.pow_le_pow_right Nat.card_pos (by
    nlinarith only [Nat.mul_le_mul_right g hu, Nat.le_mul_of_pos_right g hp]))


end FactorialThreshold
end
