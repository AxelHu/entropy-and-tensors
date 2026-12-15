import NullWindow.SeparateGerm

noncomputable section
namespace NullWindow
open Finset Function Module ExteriorSieve FactorialThreshold
open scoped Classical

variable {K V W : Type} [Field K] [AddCommGroup V] [Module K V]
  [AddCommGroup W] [Module K W] {k h r a d n : ℕ}


variable {s t : Finset (Submodule K V)} {A H T : Submodule K V}

variable [FiniteDimensional K V]

lemma independent_germs (hs : separated s) (k : ℕ)
    (X : Submodule K V → Submodule K (Alt K V (k+3)))
    (hX : ∀ H ∈ s, X H ≤ germ H (k+2)) :
    finrank K ↥(s.sup X : Submodule K (Alt K V (k+3))) =
      ∑ H ∈ s, finrank K (X H) := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert H s hH ih =>
    have he := hs H (mem_insert_self ..)
    rw [erase_insert hH] at he
    have hu : s.sup X ≤ germ (common s) (k+2) := by
      apply Finset.sup_le
      intro A hA
      exact (hX A (mem_insert_of_mem hA)).trans (germ_anti (common_le hA) _)
    have hd := (germ_disjoint he k).mono (hX H (mem_insert_self ..)) hu
    have hr := (X H).finrank_sup_add_finrank_inf_eq (s.sup X)
    rw [hd.eq_bot,finrank_bot,add_zero,
      ih (separate_subset hs (subset_insert ..)) (fun _ h => hX _ (mem_insert_of_mem h))] at hr
    rw [sup_insert,sum_insert hH]
    exact hr

/-- After charging direct regular pieces, all increments of the cluster
spans are charged separately even when they overlap in degree one. -/
theorem width_charge (hs : separated s) (k : ℕ)
    (Y : Submodule K V → Finset (Submodule K V))
    (hY : ∀ H ∈ s, Y H ⊆ t)
    (hv : ∀ H ∈ s, strip H (k+3) ≤ bands t (k+3))
    (hj : ∀ H ∈ s, ∀ A ∈ Y H, r ≤ cod (A ⊔ H)) :
    (∑ H ∈ s, (cod (H ⊓ common (Y H)) - cod H)) * r.choose (k+2) +
      (∑ H ∈ s, (cod H).choose (k+3)) ≤ volume t (k+3) := by
  let X := fun H => cluster H (Y H) (k+1)
  have hX : ∀ H ∈ s, X H ≤ germ H (k+2) := fun H _ => cluster_germ H (Y H) _
  have hT : s.sup X ≤ bands t (k+3) := by
    apply Finset.sup_le
    intro H hH
    exact sup_le (hv H hH) (inf_le_left.trans (bands_mono (hY H hH) _))
  rw [sum_mul,←sum_add_distrib]
  refine le_trans ?_ (Submodule.finrank_mono hT)
  rw [independent_germs hs k X hX]
  exact sum_le_sum fun H hH => cluster_price H (hj H hH) (k+1)


end NullWindow
end
