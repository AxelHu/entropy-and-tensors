import ClockProjections.Pivot
import ClockProjections.Errors

/-! At a separated return either every small row splits, or a row with a usable pivot exists. -/

noncomputable section
namespace ClockProjections
open Finset
open scoped Classical

variable {ι : Type*} [Fintype ι]

variable {B : Frame ι} {x D : Row ι} {U : Finset (Row ι)} {a b : ι}
    {P δ η : ℝ} {J : Finset ι}

def Repairs (B : Frame ι) (J : Finset ι) (P δ : ℝ) (x : Row ι) (v : Row ι) (j : ι) :
    Prop :=
  j ∈ J ∧ Free (pivot B v j) (J.erase j) ∧
  (∀ i, Small (pivot B v j i) (P^13)) ∧ Predicts (pivot B v j) x (P^13) δ

lemma usable {v : Row ι} (hp : 2 ≤ P) (hd : 0 ≤ δ)
    (hf : Free B J) (hB : ∀ i, Small (B i) P) (h : Predicts B x P δ)
    (hz : ∀ k, k ∉ J → v k = 0) (hv : Small v (P^3))
    (herr : ‖evalR v x‖ ≤ 2 * P^3 * δ) (hbig : ¬ Small v (1/P^7)) :
    ∃ j, Repairs B J P δ x v j := by
  have hp' : 0 < P := by linarith only [hp]
  unfold Small at hbig
  push Not at hbig
  obtain ⟨j,hj⟩ := hbig
  have hj' : v j ≠ 0 := norm_pos_iff.mp (lt_trans (by positivity) hj)
  exact ⟨j, Classical.byContradiction fun hnj => hj' (hz j hnj), pivot_free hf hz hj',
    pivot_height hp hB hv hj, pivot_predict hp hd hB h hj herr⟩

lemma repair (hp : 2 ≤ P) (hd : 0 ≤ δ) (hsmall : P^8 * δ ≤ 1)
    (hc : (Fintype.card ι : ℝ) ≤ P) (hη : 3 / P ≤ η)
    (hf : Free B J) (hB : ∀ i, Small (B i) P) (h : Predicts B x P δ)
    (h' : Predicts B (D*x) P δ)
    (hx : Small x P) (hU : ∀ u ∈ U, Small u P) (hD : Small D P)
    (hgap : 1 ≤ P * ‖D a - D b‖) (hbad : ¬ Split a b U δ η x) :
    ∃ v, ((∃ u ∈ U, v = pull B u) ∨ ∃ i, v = defect B D i) ∧
        ∃ j, Repairs B J P δ x v j := by
  have hp₁ : 1 ≤ P := by linarith only [hp]
  have hp' : 0 < P := zero_lt_one.trans_le hp₁
  by_cases hw : ∀ i, Small (defect B D i) (1/P^7)
  · obtain ⟨S,hS,hs⟩ := spaced_cut hc hp'.le hgap
    by_cases hr : ∀ u ∈ U, ‖evalR u x‖ ≤ δ → Small (pull B u) (1/P^7)
    · exact (hbad ⟨S,hS,fun u hu he => (cut_test hp₁ hc hs (hU u hu)
        hx (h.tight hp' hsmall) (hr u hu he) hw).trans hη⟩).elim
    push Not at hr
    obtain ⟨u,hu,he,hbig⟩ := hr
    refine ⟨pull B u,.inl ⟨u,hu,rfl⟩,?_⟩
    exact usable hp hd hf hB h (pull_zero hf) (pull_bound hB (hU u hu) hp'.le hc)
      (pull_error hp₁ hc hd h (hU u hu) he) hbig
  push Not at hw
  obtain ⟨i,hbig⟩ := hw
  exact ⟨defect B D i,.inr ⟨i,rfl⟩,usable hp hd hf hB h (defect_zero hf i)
    (defect_bound hp hB hD i) (defect_error hp₁ hd h h' hD i) hbig⟩

end ClockProjections
