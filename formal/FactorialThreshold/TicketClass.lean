import FactorialThreshold.Tickets
import Mathlib.Tactic.Choose

noncomputable section
namespace FactorialThreshold
open Finset Function Module ExteriorSieve
open scoped Classical

variable {K V W : Type} [Field K] [AddCommGroup V] [Module K V]
  [AddCommGroup W] [Module K W] {h : ℕ}

variable [FiniteDimensional K V] {r : ℕ}
  {s t : Finset (Submodule K V)} {A B H S : Submodule K V}

lemma largest_layer {X : Type} (s : Finset X) (f : X → ℕ) {u : ℕ} (hn : s.Nonempty)
    (h : ∀ x ∈ s, f x ≤ u) :
    ∃ b ≤ u, (s.filter fun x => f x = b).Nonempty ∧
      s.card ≤ (u+1)*(s.filter fun x => f x = b).card := by
  let U := s.image f
  have hu : U.card ≤ u+1 := by
    rw [←card_range (u+1)]
    apply card_le_card
    intro i hi
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hi
    exact mem_range.mpr (Nat.lt_succ_iff.mpr (h x hx))
  obtain ⟨b,hb,hmax⟩ := exists_max_image U (fun b => (s.filter fun x => f x = b).card)
    (hn.image f)
  have h1 := card_le_mul_card_image s _ hmax
  rw [mul_comm] at h1
  obtain ⟨x,hx,rfl⟩ := mem_image.mp hb
  exact ⟨_,h x hx,⟨x,mem_filter.mpr ⟨hx,rfl⟩⟩,h1.trans (Nat.mul_le_mul_right _ hu)⟩

lemma ticket_class [Finite K] {u g : ℕ}
    (hS : cod S = u) (hr : uniform s r) (hc : ∀ H ∈ s, H ⊔ S = ⊤) (hn : s.Nonempty)
    (hg : 0 < g) (hu : u ≤ r) (hp : 0 < r) (h : ℕ) :
    ∃ b ≤ u, ∃ t ⊆ reduced S s, t.Nonempty ∧
      (∀ Y ∈ t, Ticket S s r u g h b Y) ∧
      s.card ≤ Nat.card K ^ ((b+4*g+1)*r+u)*t.card := by
  choose! f hf hT hN using fun Y hY => ticket hS hr hc (Y := Y) hY hg hu hp h
  obtain ⟨b,hb,hbn,hbig⟩ := largest_layer s (fun H => f (cut S H)) (u := u) hn
    (fun H hH => hf _ (mem_image_of_mem _ hH))
  let t := s.filter fun H => f (cut S H) = b
  have hsub : t ⊆ s := filter_subset ..
  have hh (Y) (hY : Y ∈ reduced S t) : Y ∈ reduced S s ∧ f Y = b := by
    obtain ⟨H,hH,rfl⟩ := mem_image.mp hY
    exact ⟨mem_image_of_mem _ (hsub hH),(mem_filter.mp hH).2⟩
  refine ⟨b,hb,reduced S t,fun Y hY => (hh Y hY).1,hbn.image _,?_,?_⟩
  · intro Y hY
    rw [← (hh Y hY).2]
    exact hT _ (hh Y hY).1
  have hz : t.card ≤ Nat.card K ^ ((b+4*g+1)*r) * (reduced S t).card := by
    apply card_le_mul_card_image
    intro Y hY
    have ht := hN Y (hh Y hY).1
    rw [(hh Y hY).2] at ht
    exact (card_le_card (filter_subset_filter _ hsub)).trans ht
  rw [pow_add,mul_comm _ (Nat.card K^u),mul_assoc]
  have hq : u+1 ≤ Nat.card K ^ u :=
    (show u+1 ≤ 2^u from Nat.lt_two_pow_self).trans (Nat.pow_le_pow_left (two_field K) _)
  exact hbig.trans (Nat.mul_le_mul hq hz)


end FactorialThreshold
end
