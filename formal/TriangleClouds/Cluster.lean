import Mathlib.Combinatorics.Pigeonhole
import TriangleClouds.Maps

noncomputable section
namespace TriangleClouds
open Finset Metric Filter Topology
open scoped Classical NNReal ENNReal

lemma cluster {ι : Type*} [Fintype ι] [Nonempty ι] (f : ι → ℝ)
    (hf : ∀ i, |f i| ≤ 1) {T : ℝ} (h : 0 < T) (h' : T ≤ 1) :
    ∃ S : Finset ι, (Fintype.card ι:ℝ) * T / 3 ≤ S.card ∧
      ∃ x ∈ S, ∀ i ∈ S, |f i - f x| ≤ T := by
  let b : ℕ := ⌊2/T⌋₊ + 1
  have hb : (b:ℝ) * T ≤ 3 := by
    have e := (le_div_iff₀ h).mp (Nat.floor_le (show 0 ≤ 2/T by positivity))
    unfold b
    push_cast
    linarith
  let j (i : ι) : Fin b := ⟨⌊(f i+1)/T⌋₊,Nat.lt_succ_of_le
      (Nat.floor_mono (div_le_div_of_nonneg_right (by linarith [(abs_le.mp (hf i)).2]) h.le))⟩
  have hw (i : ι) : (j i).val * T ≤ f i + 1 ∧ f i + 1 < ((j i).val + (1:ℝ))*T := by
    have hn : 0 ≤ f i+1 := by linarith [(abs_le.mp (hf i)).1]
    exact ⟨(le_div_iff₀ h).mp (Nat.floor_le (div_nonneg hn h.le)),
      (div_lt_iff₀ h).mp (Nat.lt_floor_add_one _)⟩
  have he : (Fintype.card (Fin b)) • ((Fintype.card ι:ℝ)*T/3) ≤ (Fintype.card ι:ℝ) := by
    rw [Fintype.card_fin,nsmul_eq_mul]
    linarith [mul_le_mul_of_nonneg_left hb (Nat.cast_nonneg (α := ℝ) (Fintype.card ι))]
  obtain ⟨d,hd⟩ := Fintype.exists_le_card_fiber_of_nsmul_le_card j he
  let S := univ.filter (fun i => j i = d)
  have hs : S.Nonempty := by
    apply card_pos.mp
    have hc : 0 < (Fintype.card ι:ℝ) := by exact_mod_cast Fintype.card_pos
    have : 0 < (S.card : ℝ) := lt_of_lt_of_le (by positivity) hd
    exact_mod_cast this
  obtain ⟨x,hx⟩ := hs
  refine ⟨S,hd,x,hx,?_⟩
  intro i hi
  have e : j i = j x := (mem_filter.mp hi).2.trans (mem_filter.mp hx).2.symm
  have u := hw i
  rw [e] at u
  rw [abs_le]
  constructor <;> linarith [hw x]

end TriangleClouds
