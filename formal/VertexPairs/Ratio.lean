import VertexPairs.Deficit
import VertexPairs.Perturb

/-! A simultaneous strict bound for all choices of centre and matching, including all
fixed-point-free involutions. -/
noncomputable section
open Finset Module
open scoped RealInnerProductSpace
namespace VertexPairs
variable {E I : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [DecidableEq I]
  {v : I → E} {z : ℝ}
set_option maxHeartbeats 1400000

variable [Fintype I]
local notation "nI" => (Fintype.card I : ℝ)

lemma Gram.strict (h : Gram v nI⁻¹) (hn : 3 ≤ nI) (c : Sites I)
    (σ : Sites I → Sites I) :
    (nI-1+1/6000) * (∑ i, dist (point v i) (point v (σ i))) <
      nI * (∑ i, dist (point v i) (point v c)) := by
  have hc : (∑ _i : Sites I, (1:ℝ)) = 40*nI^2 := by
    simp [Sites];ring
  have hl := h.row hn c
  rw [sum_sub_distrib,hc] at hl
  have ht : (∑ i, dist (point v i) (point v (σ i))) ≤ 40*nI^2 :=
    (sum_le_sum fun i _ => h.diameter hn i (σ i)).trans_eq hc
  have hp : 0 < nI := by linarith
  linarith [mul_lt_mul_of_pos_left hl hp, mul_le_mul_of_nonneg_left ht
    (show 0 ≤ nI-1+1/6000 by linarith)]

/-- In dimension d ≥ 2, the optimal vertex-centred star can be more than
2(d + 1/6000)/(d+1) times the length of a maximum perfect matching. -/
theorem counterexample (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {d : ℕ} (hd : 2 ≤ d) (hf : finrank ℝ E = d) :
    ∃ P : Fin (40*(d+1)^2) → E, Function.Injective P ∧
      ∀ c (σ : Fin (40*(d+1)^2) → Fin (40*(d+1)^2)),
      ((d:ℝ)+1/6000) * (∑ i, dist (P i) (P (σ i))) <
        ((d:ℝ)+1) * (∑ i, dist (P i) (P c)) := by
  haveI : Nontrivial E := (Module.finrank_pos_iff_of_free ℝ E).mp (by omega)
  let J := Fin (d+1)
  obtain ⟨v,hv⟩ := simplex E hf
  have hc : (Fintype.card J:ℝ) = (d:ℝ)+1 := by simp [J]
  have hn : 3 ≤ (Fintype.card J:ℝ) := by
    exact_mod_cast (show 3 ≤ Fintype.card J by simp [J];omega)
  have h : Gram v (Fintype.card J:ℝ)⁻¹ := by rw [hc];exact hv
  obtain ⟨P,hi,hp⟩ := perturb (point v) (h.strict hn)
  have hj : Fintype.card (Sites J) = 40*(d+1)^2 := by simp [Sites,J];ring
  let e := ((Fintype.equivFin (Sites J)).trans (finCongr hj)).symm
  refine ⟨P ∘ e,hi.comp e.injective,fun c σ => ?_⟩
  have hq := hp (e c) (e ∘ σ ∘ e.symm)
  rw [← e.sum_comp (fun i => dist (P i) (P ((e ∘ σ ∘ e.symm) i))),
      ← e.sum_comp (fun i => dist (P i) (P (e c))),hc] at hq
  simpa [Function.comp_def] using hq

end VertexPairs
