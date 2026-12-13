import Mathlib.GroupTheory.Frattini

/-!
# A common block in the normal partitions of a non-solvable group

This uses only solvability and the Frattini theorem.  In particular it does
not require the classification of finite simple groups.
-/

namespace NormalCodes
open Subgroup

variable {G : Type*} [Group G] [Finite G]

/-- A proper subgroup `H` with a normal supplement `P` such that each
normal subgroup either contains the supplement or lies in `H`. -/
structure Split (P H : Subgroup G) : Prop where
  normal : P.Normal
  proper : H ≠ ⊤
  covers : P ⊔ H = ⊤
  dichotomy : ∀ K : Subgroup G, K.Normal → P ≤ K ∨ K ≤ H

private lemma avoids_frattini {Q : Type*} [Group Q] [Finite Q]
    (h : ¬IsSolvable Q) {U : Subgroup Q} {n : ℕ} (hu : derivedSeries Q n ≤ U) :
    ∃ H : Subgroup Q, IsCoatom H ∧ ¬U ≤ H := by
  by_contra! he
  have hUF : U ≤ frattini Q := by
    unfold frattini Order.radical
    exact le_iInf fun H => le_iInf fun hH => he H hH
  have hF := frattini_nilpotent (G := Q)
  have hq : IsSolvable (Q ⧸ frattini Q) := by
    refine ⟨⟨n, ?_⟩⟩
    rw [← map_derivedSeries_eq (QuotientGroup.mk'_surjective (frattini Q)),
      Subgroup.map_eq_bot_iff, QuotientGroup.ker_mk']
    exact hu.trans hUF
  apply h
  apply solvable_of_ker_le_range (frattini Q).subtype (QuotientGroup.mk' (frattini Q))
  rw [QuotientGroup.ker_mk', range_subtype]

/-- A non-solvable finite group has a simultaneous independent factor
in its diagram of normal partitions. -/
theorem exists_split (hg : ¬IsSolvable G) :
    ∃ P H : Subgroup G, Split P H := by
  let bad : Set (Subgroup G) := {K | K.Normal ∧ ∀ n, ¬ derivedSeries G n ≤ K}
  have hbot : ⊥ ∈ bad :=
    ⟨inferInstance, fun n hn => hg ⟨⟨n, le_bot_iff.mp hn⟩⟩⟩
  obtain ⟨N, ⟨hNn, hNb⟩, hmax⟩ :=
    (Set.toFinite bad).exists_maximal ⟨⊥, hbot⟩
  let f := QuotientGroup.mk' N
  have hf : Function.Surjective f := QuotientGroup.mk'_surjective N
  have hk : f.ker = N := QuotientGroup.ker_mk' N
  have hQ : ¬IsSolvable (G ⧸ N) := by
    rintro ⟨⟨n, hn⟩⟩
    apply hNb n
    rwa [← hk, ← Subgroup.map_eq_bot_iff, map_derivedSeries_eq hf]
  have hhit : ∀ K : Subgroup G, K.Normal → ¬ K ≤ N →
      ∃ n, derivedSeries (G ⧸ N) n ≤ K.map f := by
    intro K hK hKN
    by_contra! h
    apply hKN
    apply le_trans le_sup_left
    apply hmax _ le_sup_right
    refine ⟨inferInstance, fun n hn => h n ?_⟩
    rw [← map_derivedSeries_eq hf, map_le_iff_le_comap, comap_map_eq, hk]
    exact hn
  let live : Set (Subgroup G) := {K | K.Normal ∧ ¬ K ≤ N}
  have htop : ⊤ ∈ live := ⟨inferInstance, hNb 0⟩
  obtain ⟨P, ⟨hPn, hPN⟩, hmin⟩ :=
    (Set.toFinite live).exists_minimal ⟨⊤, htop⟩
  obtain ⟨m, hm⟩ := hhit P hPn hPN
  obtain ⟨B, hB, hPB⟩ := avoids_frattini hQ hm
  let H := B.comap f
  have hH : IsCoatom H := isCoatom_comap_of_surjective hf hB
  have hNH : N ≤ H := hk ▸ ker_le_comap f B
  have hPH : ¬ P ≤ H := fun h => hPB (map_le_iff_le_comap.mpr h)
  refine ⟨P, H, hPn, hH.1, hH.2 _ (lt_of_le_not_ge le_sup_right
    (fun h => hPH (le_sup_left.trans h))), ?_⟩
  intro K hK
  by_cases hKN : K ≤ N
  · exact Or.inr (hKN.trans hNH)
  left
  obtain ⟨n, hn⟩ := hhit K hK hKN
  have hcomm : ¬ ⁅P, K⁆ ≤ N := by
    intro h
    have hzero : (⁅P, K⁆).map f = ⊥ :=
      (Subgroup.map_eq_bot_iff _).mpr (h.trans hk.ge)
    apply hQ
    refine ⟨⟨max m n + 1, le_bot_iff.mp ?_⟩⟩
    rw [derivedSeries_succ, ← hzero, map_commutator]
    exact commutator_mono ((derivedSeries_antitone _ (le_max_left _ _)).trans hm)
      ((derivedSeries_antitone _ (le_max_right _ _)).trans hn)
  exact (hmin (y := ⁅P, K⁆) ⟨inferInstance, hcomm⟩ (commutator_le_left _ _)).trans
    (commutator_le_right _ _)

end NormalCodes
