import ValuedHulls.Trace
import Mathlib.Data.Finset.Max

/-! A function with short polynomial slices is determined on the whole layer by
its values on the nonintersecting tuples. -/
noncomputable section
namespace ValuedHulls
open Finset Fintype
open scoped BigOperators Classical

namespace Trace
open Polynomial

variable {I E : Type*} [Fintype I] [DecidableEq I]
  {U : I → Set E} {d r : ℕ}

theorem detect (h : Redundant U d) (hr : ∀ x, #(labels U x) ≤ r)
    {t : I → ℚ} (ht : Function.Injective t) {f : Finset I → ℚ}
    (hl : ∀ S : Finset I, #S = d → ∃ P : ℚ[X], P.natDegree + r < Fintype.card I ∧
      ∀ j ∉ S, P.eval (t j) = f (insert j S))
    (hf : ∀ S ∈ bad U d, f S = 0) :
    ∀ S : Finset I, #S = d+1 → f S = 0 := by
  intro S hs
  by_contra! hn
  let F := (powersetCard (d+1) (univ : Finset I)).filter fun T => f T ≠ 0
  have hF : F.Nonempty := ⟨S,mem_filter.mpr ⟨mem_powersetCard.mpr ⟨subset_univ _,hs⟩,hn⟩⟩
  obtain ⟨T,hT,hm⟩ := exists_max_image F (fun A => #(Seen U A)) hF
  obtain ⟨hh,hne⟩ := mem_filter.mp hT
  have hc := (mem_powersetCard.mp hh).2
  have hx : (Shared U T).Nonempty := by
    by_contra e
    exact hne (hf T (mem_bad.mpr ⟨hc,e⟩))
  obtain ⟨i,hi,he⟩ := h T hc hx
  have ht' : #(T.erase i) = d := by rw [card_erase_of_mem hi,hc]; omega
  obtain ⟨P,hP,hj⟩ := hl (T.erase i) ht'
  have hv (j) (h : j ∉ Seen U T) : P.eval (t j) = 0 := by
    have hn' : j ∉ T.erase i := fun e => h (inside _ _ (mem_erase.mp e).2)
    rw [hj _ hn']
    by_contra e
    have hu : insert j (T.erase i) ∈ F := mem_filter.mpr
      ⟨mem_powersetCard.mpr ⟨subset_univ _,by rw [card_insert_of_notMem hn',ht']⟩,e⟩
    exact (increases he h).not_ge (hm _ hu)
  let Z := (Seen U T)ᶜ
  have hz : P.natDegree < #Z := by
    have := bounded hx hr
    unfold Z
    rw [card_compl]
    omega
  have eq := P.eq_zero_of_natDegree_lt_card_of_eval_eq_zero'
    (Z.image t) (by
      intro y hy
      obtain ⟨j,hc,rfl⟩ := mem_image.mp hy
      exact hv j (mem_compl.mp hc)) (by rw [card_image_of_injective _ ht]; exact hz)
  have hui := hj i (notMem_erase _ _)
  rw [insert_erase hi,eq,eval_zero] at hui
  exact hne hui.symm

end Trace

end ValuedHulls
