import BilinearMoments.Equation
import BilinearMoments.Link

noncomputable section
namespace BilinearMoments
open Finset Function Module
open scoped Classical

variable {K V X : Type} [Field K] [AddCommGroup V] [Module K V]
  [AddCommGroup X] [Module K X] {ι : Type} {n s m l v r q j N b c d : ℕ}


open ExteriorSieve FactorialThreshold
variable [Fintype ι] [FiniteDimensional K V]

theorem exterior_charge [Finite K] (P : Option ι → Submodule K V) (hm : 0 < m)
    (hr : 0 < r) (hP : ∀ i, cod (P i) = r) (a : ℝ) (ha : 0 ≤ a) :
    let U := fun i => (P i).dualAnnihilator
    let s := (Fintype.card ι + 1)*r - finrank K ↥(⨆ i, U i)
    let b := (Fintype.card ι + 1)*r.choose 2 - finrank K ↥(⨆ i, strip (P i) 2)
    ∃ F : Flag (ordinary U) m (m*r),
      (∑ i ∈ range (m*r), F.size i) = s ∧
      (∑ i ∈ range (m*r), (F.size i:ℝ) * room (m*r) F.number F.rate r i) -
        a*(r-1:ℝ)*s + 2*a*b ≤
        -debit (m*r) F.number F.rate r (a-Fintype.card ι) +
        2*a*(loss (Fintype.card ι) + (Fintype.card ι:ℝ)/8) := by
  intro U s b
  have hu (i) : finrank K (U i) = r := by
    have he := Subspace.finrank_add_finrank_dualAnnihilator_eq (P i)
    have hh := cod_add (P i)
    rw [hP i] at hh
    change finrank K (P i).dualAnnihilator = r
    omega
  have hs : finrank K (ordinary U) = s := by
    have := ordinary_count U hu
    unfold s
    omega
  have hb : finrank K (exterior U) = b := by
    have hh := def_count P hP
    change finrank K (exterior U) + _ = _ at hh
    unfold b
    omega
  obtain ⟨F⟩ := flag_exists (ordinary U) hm hr (ordinary_width U hu)
  refine ⟨F,F.total_size.trans hs,?_⟩
  have h := F.profile_charge hm (assembles U) a ha
  rw [assemble_rank,hs,hb,finrank_pi] at h
  exact h


end BilinearMoments
end
