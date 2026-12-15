import FactorialThreshold.Tariff

noncomputable section
namespace FactorialThreshold
open Finset Function Module ExteriorSieve
open scoped Classical

variable {K V W : Type} [Field K] [AddCommGroup V] [Module K V]
  [AddCommGroup W] [Module K W] {h : ℕ}

variable [FiniteDimensional K V] {r : ℕ}
  {s t : Finset (Submodule K V)} {A B H S : Submodule K V}

variable {u g b : ℕ} {z : Finset (Submodule K S)}

lemma pull_witness (hS : cod S = u) (hr : uniform s r) (hc : ∀ H ∈ s, H ⊔ S = ⊤)
    (hA : A ≤ S) (hR : cod A = r) (hh : 0 < h) (hb : b ≤ u)
    (hz : z ⊆ reduced S s) (hn : z.Nonempty)
    (ht : ∀ Y ∈ z, Ticket S s r u g h b Y) :
    ∃ t ⊆ insert A s, t.Nonempty ∧ t.card ≤ z.card + (2 + u/g) ∧
      pressure z r (h+1) + h*b*(r-u).choose (h+1) ≤
      pressure t r (h+1) + r*((h+1)*u).choose (h+1) := by
  choose! f hf hfe using fun Y hY => mem_image.mp (hz (show Y ∈ z from hY))
  obtain ⟨Y,hY⟩ := hn
  obtain ⟨l,hl,hln,hle,hlc,hlv⟩ := ht Y hY
  let t := z.image f ∪ l
  have hts : t ⊆ s := by
    intro X hX
    rcases mem_union.mp hX with h0|h0
    · obtain ⟨U,hU,rfl⟩ := mem_image.mp h0
      exact hf U hU
    exact hl h0
  have htz : reduced S t = z := by
    ext U
    constructor
    · intro hU
      obtain ⟨X,hX,rfl⟩ := mem_image.mp hU
      rcases mem_union.mp hX with h0|h0
      · obtain ⟨X',hX',rfl⟩ := mem_image.mp h0
        rwa [hfe X' hX']
      rwa [hle X h0]
    intro hU
    exact mem_image.mpr ⟨f U,mem_union_left _ (mem_image_of_mem _ hU),hfe U hU⟩
  refine ⟨insert A t,insert_subset_insert A hts,insert_nonempty ..,?_,?_⟩
  · have h1 : t.card ≤ (z.image f).card + l.card := card_union_le ..
    have h2 : (z.image f).card ≤ z.card := card_image_le
    have h3 := card_insert_le A t
    omega
  have hr' : uniform t r := fun X h => hr X (hts h)
  have hc' := fun X h => hc X (hts h)
  have hlt : l ⊆ t := subset_union_right
  have hv := fibre_reserve hr' hc' hlt hln hle hlv
  rw [←htz]
  exact tariff hS hr' hc' hA hR hh hb hv


end FactorialThreshold
end
