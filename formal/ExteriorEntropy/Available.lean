import ExteriorEntropy.Incidence

noncomputable section
namespace ExteriorEntropy
open Finset Function Module ExteriorSieve FactorialThreshold NullWindow
open scoped Classical

variable {K V W : Type} [Field K] [AddCommGroup V] [Module K V]
  [AddCommGroup W] [Module K W] {k h r a d n : ℕ}

variable {s t l : Finset (Submodule K V)} {A S T H U : Submodule K V}
variable {x : Dual K V} {X : Finset (Dual K V)}

def avoid (s : Finset (Submodule K V)) (x : Dual K V) :=
  s.filter fun H => ¬ H ≤ x.ker

def usable (s : Finset (Submodule K V)) (x : Dual K V) : Prop :=
  x ≠ 0 ∧ (through s x).Nonempty ∧ 2*(through s x).card ≤ s.card ∧
    common (avoid s x) = common s

lemma avoid_sub (s : Finset (Submodule K V)) (x : Dual K V) : avoid s x ⊆ s :=
  filter_subset ..

lemma common_avoid (he : common l = common s) (h : l ⊆ avoid s x) :
    common (avoid s x) = common s := by
  apply le_antisymm
  · exact (le_iInf fun _ => le_iInf fun hH => common_le (h hH) :
      common (avoid s x) ≤ common l).trans he.le
  exact le_iInf fun _ => le_iInf fun hH => common_le (avoid_sub s x hH)

variable [FiniteDimensional K V] [Finite K]

/-- Excluding a spanning family and the heavy points still leaves a
positive proportion of all point-site incidences. -/
theorem available (hs : uniform s r) (hq : 8 ≤ Nat.card K^r)
    (hn : 2*(4*(width s+2))^r ≤ s.card) :
    ∃ X : Finset (Dual K V), (∀ x ∈ X, usable s x) ∧
        s.card * Nat.card K^r ≤ 16 * mass s X := by
  obtain ⟨l,hl,he,hd⟩ := anchor s
  have hp : 0 < s.card := lt_of_lt_of_le (by positivity) hn
  let Y := (shadow s).filter fun x => s.card < 2*(through s x).card
  let Z := shadow l ∪ Y
  have hz : Z.card ≤ (width s+2)*Nat.card K^r := by
    rw [add_mul]
    exact (card_union_le ..).trans (Nat.add_le_add
      ((guard_card (fun H h => (hs H (hl h)).le)).trans (Nat.mul_le_mul_right _ hd))
      (heavy_count hs hp))
  refine ⟨shadow s \ Z,?_,outside_mass hs hq hz hn⟩
  intro x hx
  obtain ⟨hv,hz'⟩ := mem_sdiff.mp hx
  obtain ⟨H,hH,hpH⟩ := mem_biUnion.mp hv
  obtain ⟨h0,hxH⟩ := (mem_points ..).mp hpH
  refine ⟨h0,⟨H,mem_filter.mpr ⟨hH,hxH⟩⟩,?_,common_avoid he ?_⟩
  · exact le_of_not_gt fun ha => hz' (mem_union_right _ (mem_filter.mpr ⟨hv,ha⟩))
  intro U hu
  exact mem_filter.mpr ⟨hl hu,fun ht =>
    hz' (mem_union_left _ (point_sub hu ((mem_points ..).mpr ⟨h0,ht⟩)))⟩

end ExteriorEntropy
end
