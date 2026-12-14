import SliceDescent.Shifts
import Mathlib.RingTheory.Trace.Basic
import Mathlib.GroupTheory.SpecificGroups.Cyclic

/-! Sharpness for every cyclic Galois extension, in genuine scalar-extension
coordinates and in all characteristics. -/
namespace SliceDescent
open Finset Module
noncomputable section
variable {K L : Type*} [Field K] [Field L] [Algebra K L] {d n N : ℕ}
    {J : Type*} [Fintype J]
open CyclicCovers
variable [FiniteDimensional K L] [IsGalois K L] [IsCyclic (L ≃ₐ[K] L)]

theorem trace_shifts (hN : N = finrank K L) [NeZero N] :
    ∃ σ : ZMod N → (L ≃ₐ[K] L),
      (∀ a t x, σ (a+t) x = σ t (σ a x)) ∧
      (∀ x, algebraMap K L (Algebra.trace K L x) = ∑ t, σ t x) := by
  classical
  have he : Nonempty (Multiplicative (ZMod N) ≃* (L ≃ₐ[K] L)) := by
    rw [hN,← IsGalois.card_aut_eq_finrank]
    exact ⟨zmodCyclicMulEquiv inferInstance⟩
  obtain ⟨e⟩ := he
  let f := Multiplicative.ofAdd.trans e.toEquiv
  refine ⟨f,?_,?_⟩
  · intro a t x
    rw [add_comm a t]
    change e (Multiplicative.ofAdd t * Multiplicative.ofAdd a) x = _
    rw [map_mul,AlgEquiv.mul_apply]; rfl
  · intro x
    rw [trace_eq_sum_automorphisms]
    exact (f.sum_comp fun g => g x).symm

omit [IsCyclic (L ≃ₐ[K] L)] in
lemma lower_bound (hd : 2 ≤ d) (hN : N = finrank K L)
    (C : (Fin d → J) → K)
    (he : sr K (form C) = side d N * N) :
    d * level d (N-1) * (level d (N-1)+1) ≤ 2 * sr L (extend L C) := by
  have hp : 0 < N := by rw [hN]; exact Module.finrank_pos
  obtain ⟨hn,_,_,hs⟩ := side_bounds hd hp
  have ht := simple (Field.powerBasisOfFiniteOfSeparable K L) hd C
  dsimp only at ht
  rw [← (Field.powerBasisOfFiniteOfSeparable K L).finrank,← hN,he] at ht
  have hc : (d:ℤ)*↑(level d (N-1))-↑(N-1:ℕ) = ↑(side d N) := by
    apply sub_eq_iff_eq_add.mpr
    exact_mod_cast hs.symm
  rw [hc,Nat.cast_mul] at ht
  have hu : ((d:ℤ)*↑(level d (N-1))*(↑(level d (N-1))+1)) * (↑(side d N) * (N:ℤ)) ≤
      (2 * ↑(sr L (extend L C))) * (↑(side d N) * (N:ℤ)) := by
    apply ht.trans
    exact le_of_eq (by ring)
  exact_mod_cast (le_of_mul_le_mul_right hu (by positivity))

theorem cyclic_sharp (K L : Type*) [Field K] [Field L] [Algebra K L]
    [FiniteDimensional K L] [IsGalois K L] [IsCyclic (L ≃ₐ[K] L)]
    (hd : 2 ≤ d) :
    let N := finrank K L
    let m := side d N * N
    let k := level d (N-1)
    ∃ C : (Fin d → Fin m) → K,
      sr K (form C) = m ∧ 2 * sr L (extend L C) = d*k*(k+1) := by
  classical
  let N := finrank K L
  have hp : 0 < N := Module.finrank_pos
  letI : NeZero N := ⟨hp.ne'⟩
  let n := side d N
  have hn : 0 < n := (side_bounds hd hp).1
  have h : finrank K (Fin n → L) = n*N := by
    rw [finrank_pi_fintype]; simp [N]
  let B : Basis (Fin (n*N)) K (Fin n → L) :=
    (finBasis K (Fin n → L)).reindex (finCongr h)
  obtain ⟨σ,hσ,hℓ⟩ := trace_shifts (K:=K) (L:=L) (N:=N) rfl
  obtain ⟨f,hf⟩ := split_witness hd rfl B σ hσ (Algebra.trace K L) hℓ
  have he := coeffs_rank B (Algebra.trace K L) f hd hn (Algebra.trace_ne_zero K L)
  exact ⟨_,he,le_antisymm hf (lower_bound hd rfl _ he)⟩

end
end SliceDescent
