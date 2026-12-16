import PeakPressure.Extraction
import PeakPressure.Fast
import Mathlib.Analysis.SpecialFunctions.Log.Base

/-! Pressure failure produces a strict finite witness. The drift need not match the failing pressure. -/
noncomputable section
open Finset
namespace PeakPressure
set_option maxHeartbeats 1200000
variable {ι : Type*}

open Real

def rich (K : Set (ℝ × ℝ)) (s : ℝ) :=
  ∃ t : ℝ, s < t ∧ lower K t

theorem dy_strict : StrictMono dy :=
  fun _ _ h => Real.rpow_lt_rpow_of_exponent_lt (by norm_num) h

theorem realize_log {x C : ℝ} (hc : dy x < C) :
    ∃ h : ℝ, dy h ≤ C ∧ x < h := by
  have hm : dy (logb 2 C) = C := rpow_logb (by norm_num) (by norm_num) ((dy_pos _).trans hc)
  exact ⟨_,hm.le,dy_strict.lt_iff_lt.mp (by rwa [hm])⟩

def test (a b : ι → ℝ) (K : Set (ℝ × ℝ)) (d : ℝ) : Prop :=
  ∀ (v : List ι), v ≠ [] → ∀ W : Finset (List ι), (∀ w ∈ W, w.Perm v) →
   ∀ h : ℝ, dy h ≤ (W.card:ℝ) → lower K (score (total a v) (total b v) h d)

theorem total_pos {b : ι → ℝ} (hb : ∀ i, 0 < b i) {v : List ι} (hv : v ≠ []) :
    0 < total b v := by
  have h (w : List ι) : 0 ≤ total b w := by
    induction w with
    | nil => simp [total]
    | cons i w ih => exact add_nonneg (hb i).le ih
  cases v with
  | nil => contradiction
  | cons i w => exact add_pos_of_pos_of_nonneg (hb i) (h w)

variable {a b : ι → ℝ} {s d : ℝ} {K : Set (ℝ × ℝ)}

theorem fail_price [Fintype ι] (ht : test a b K d) (P : ι → ℝ)
    (hp : 1 < ∑ i, dy (-P i))
    (htest : ∀ v : List ι, v ≠ [] → ∀ h : ℝ,
      score (total a v) (total b v) h d ≤ s → h ≤ total P v) :
    rich K s := by
  classical
  obtain ⟨v,W,hv,hw,hh⟩ := extract hp
  obtain ⟨h,he,hg⟩ := realize_log hh
  exact ⟨_,lt_of_not_ge (fun e => hg.not_ge (htest v hv h e)), ht v hv W hw h he⟩

theorem witness [Fintype ι] (ht : test a b K d) (hb : ∀ i, 0 < b i)
    (hd : 0 ≤ d) (hs : s ≤ 1+d)
    (hf : ¬((∑ i, dy (-front a b s i) ≤ 1) ∧ (∑ i, dy (-back a b s d i) ≤ 1))) :
    rich K s := by
  rcases or_iff_not_imp_left.mpr (show ¬(1 < ∑ i, dy (-front a b s i)) →
      1 < ∑ i, dy (-back a b s d i) from fun h =>
        lt_of_not_ge (fun he => hf ⟨le_of_not_gt h,he⟩)) with h|h
  · refine fail_price ht _ h ?_
    intro v hv x he
    rw [total_front]
    exact ((cap (total_pos hb hv) hd hs).mp he).1
  · refine fail_price ht _ h ?_
    intro v hv x he
    rw [total_back]
    exact ((cap (total_pos hb hv) hd hs).mp he).2

theorem not_rich (hs : 0 ≤ s) (h : upper K s) : ¬rich K s := by
  rintro ⟨t,ht,hl⟩
  obtain ⟨u,hu,hu'⟩ := exists_between ht
  obtain ⟨v,hv,hv'⟩ := exists_between hu
  obtain ⟨N,hN⟩ := h v hv
  obtain ⟨M,hM⟩ := hl u (hs.trans hu.le) hu'
  let n := N+M+1
  obtain ⟨Q,hQ,hK,hq⟩ := hM n (by unfold n;omega)
  have hpos : (0:ℝ) < n := by exact_mod_cast (show 0 < n from Nat.succ_pos _)
  exact (dy_strict (mul_lt_mul_of_pos_right hv' hpos)).not_ge
    (hq.trans (hN n (by unfold n;omega) Q hQ hK))

end PeakPressure
