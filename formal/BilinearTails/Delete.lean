import BilinearTails.Reflection

noncomputable section
namespace BilinearTails
open Finset Function Module
open scoped Classical

variable {K V X : Type} [Field K] [AddCommGroup V] [Module K V]
  [AddCommGroup X] [Module K X] {ι : Type} {n s m l v r q j N b c d : ℕ}

open BilinearExplosion BilinearMoments
variable [Fintype ι]

abbrev relations (U : ι → Submodule K V) :=
  family U ⊓ LinearMap.ker summation

abbrev drop (U : ι → Submodule K V) (i : ι) :=
  relations U ⊓ LinearMap.ker (LinearMap.proj i)

abbrev smaller (U : ι → Submodule K V) := ⨆ i, drop U i

/-- A tuple is viewed as one map into the ordinary relation space. -/
abbrev pack (B : ι → Bi K V) := LinearMap.pi B

variable (U : ι → Submodule K (Dual K V)) (B : ι → Bi K V)

/-- The map obtained by reducing the contractions modulo all
relations supported on proper subtuples. -/
abbrev shadow := (smaller U).mkQ.comp (pack B)

lemma ker_le (hb : ∀ x, pack B x ∈ relations U) (i : ι) :
    LinearMap.ker (B i) ≤ LinearMap.ker (shadow U B) := by
  intro x hx
  change Submodule.Quotient.mk (pack B x) = 0
  exact (Submodule.Quotient.mk_eq_zero _).mpr
    ((le_iSup (drop U) i) ⟨hb x,hx⟩)

lemma pair_erased {i j k : ι} (hki : k ≠ i) (hkj : k ≠ j)
    {y : Dual K V} (hi : y ∈ U i) (hj : y ∈ U j) :
    Pi.single i y - Pi.single j y ∈ smaller U := by
  apply le_iSup (drop U) k
  refine ⟨⟨?_,?_⟩,?_⟩
  · apply Submodule.sub_mem
    · intro a
      by_cases ha : a = i
      · subst a;rw [Pi.single_eq_same];exact hi
      rw [Pi.single_eq_of_ne ha];exact Submodule.zero_mem _
    · intro a
      by_cases ha : a = j
      · subst a;rw [Pi.single_eq_same];exact hj
      rw [Pi.single_eq_of_ne ha];exact Submodule.zero_mem _
  · change summation (Pi.single i y - Pi.single j y) = (0 : Dual K V)
    simp [map_sub,addall,Pi.single_apply]
  change (Pi.single i y - Pi.single j y : ι → Dual K V) k = 0
  simp [Pi.single_eq_of_ne hki,Pi.single_eq_of_ne hkj]

theorem shadow_zero (hb : ∀ x, pack B x ∈ relations U) {i j k : ι}
    (hij : j ≠ i) (hki : k ≠ i) (hkj : k ≠ j)
    {x : V} (h : B i x ∈ U j) : shadow U B x = 0 := by
  let p : ι → Dual K V := Pi.single i (B i x) - Pi.single j (B i x)
  have ht : p ∈ smaller U := pair_erased U hki hkj ((hb x).1 i) h
  have hp : smaller U ≤ relations U := iSup_le (fun _ => inf_le_left)
  have hk : pack B x - p ∈ drop U i := by
    refine ⟨Submodule.sub_mem _ (hb x) (hp ht),?_⟩
    change B i x - p i = 0
    simp [p,Pi.single_eq_of_ne hij.symm]
  change Submodule.Quotient.mk (pack B x) = 0
  rw [Submodule.Quotient.mk_eq_zero]
  exact (Submodule.sub_mem_iff_left _ ht).mp ((le_iSup (drop U) i) hk)

theorem shadow_rank [FiniteDimensional K V] (hb : ∀ x, pack B x ∈ relations U)
    (ha : ∀ i, ZeroDiag (B i)) {i j k : ι}
    (hij : j ≠ i) (hki : k ≠ i) (hkj : k ≠ j) :
    2 * finrank K (LinearMap.range (shadow U B)) ≤ rk (B i) := by
  apply half_rank (ha i)
  intro x hx
  apply shadow_zero U B hb hij hki hkj
  obtain ⟨z,hz⟩ := row_le (ha j) (ker_le U B hb j) hx
  rw [← hz]
  exact (hb z).1 j

end BilinearTails
end
