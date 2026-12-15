import ExteriorEntropy.BatchStep
import FactorialThreshold.Points

noncomputable section
namespace ExteriorEntropy
open Finset Function Module ExteriorSieve FactorialThreshold NullWindow
open scoped Classical

variable {K V W : Type} [Field K] [AddCommGroup V] [Module K V]
  [AddCommGroup W] [Module K W] {k h r a d n : ℕ}

variable {s t l : Finset (Submodule K V)} {A S T H U : Submodule K V}

variable [FiniteDimensional K V]

lemma anchor (s : Finset (Submodule K V)) :
    ∃ t ⊆ s, common t = common s ∧ t.card ≤ width s := by
  induction s using Finset.induction_on with
  | empty => exact ⟨∅,Subset.refl _,rfl,by simp⟩
  | @insert H s hH ih =>
    obtain ⟨t,ht,hc,hs⟩ := ih
    have hsub := (subset_insert H s)
    have hle : common (insert H s) ≤ common s := by rw [common_insert]; exact inf_le_right
    by_cases h : width s = width (insert H s)
    · exact ⟨t,ht.trans hsub,hc.trans (cod_eq hle h.symm).symm,hs.trans h.le⟩
    refine ⟨insert H t,insert_subset_insert H ht,by rw [common_insert,common_insert,hc],?_⟩
    have := width_mono hsub
    have := card_insert_le H t
    omega

lemma guard_next (l : Finset (Submodule K V))
    (hh : cod H ≤ a) (hl : ∀ Y ∈ l, cod Y ≤ a) (hs : cod S = 1) :
    let g := insert H (l.image fun Y => Y ⊓ S)
    g.card ≤ l.card + 1 ∧ ∀ Y ∈ g, cod Y ≤ a+1 := by
  dsimp only
  refine ⟨(card_insert_le ..).trans (Nat.add_le_add_right card_image_le _),?_⟩
  intro Y hY
  rcases mem_insert.mp hY with rfl|hY
  · omega
  obtain ⟨Z,hZ,rfl⟩ := mem_image.mp hY
  have := cod_lattice Z S
  have := hl _ hZ
  omega

variable [Finite K] {X : Finset (Dual K V)}

lemma guard_card (hl : ∀ Y ∈ l, cod Y ≤ a) :
    (shadow l).card ≤ l.card * Nat.card K ^ a := by
  apply card_biUnion_le.trans
  calc
    _ ≤ ∑ _ ∈ l, Nat.card K ^ a := by
      apply sum_le_sum
      intro Y hY
      rw [card_points]
      exact (Nat.sub_le ..).trans (Nat.pow_le_pow_right (Nat.card_pos) (hl _ hY))
    _ = _ := by simp

lemma unguarded (hx : ∀ x ∈ X, x ≠ 0) (hl : ∀ Y ∈ l, cod Y ≤ a)
    (h : l.card * Nat.card K ^ a < X.card) :
    ∃ x ∈ X, ∀ Y ∈ l, Y ⊔ x.ker = ⊤ := by
  obtain ⟨x,hx',hn⟩ := exists_mem_notMem_of_card_lt_card ((guard_card hl).trans_lt h)
  refine ⟨x,hx',fun Y hY => projects (point_cod (hx x hx')) fun he => ?_⟩
  exact hn (point_sub hY ((mem_points ..).mpr ⟨hx x hx',he⟩))


end ExteriorEntropy
end
