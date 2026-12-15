import ValuedHulls.Loads

/-! Many large linear spans. For affine spans every point is a permissible first pivot. -/
noncomputable section
namespace ValuedHulls
open Finset Fintype
open scoped BigOperators Classical

namespace Pivot

variable {E D K Γ : Type*} [Field K] [LinearOrderedCommGroupWithZero Γ]
  [Fintype D] (ν : Valuation K Γ) (v : E → D → K) (X : Finset E) (q : ℕ)

lemma large (hq₀ : q ≤ #X) : (#X - q).choose (Fintype.card D) ≤ #(rich ν v X q) := by
  induction X using Finset.strongInductionOn generalizing D with
  | _ X ih =>
    by_cases he : Fintype.card D = 0
    · rw [he,Nat.choose_zero_right]
      apply card_pos.mpr
      refine ⟨∅,(rich_iff _ _ _ _ _).mpr ⟨⟨empty_subset _,by simp [he]⟩,?_⟩⟩
      have h : support ν v X ∅ = X := by
        apply filter_true_of_mem
        intro x _
        refine ⟨fun _ => 0,by simp,fun i => ?_⟩
        have := Fintype.card_pos_iff.mpr (show Nonempty D from ⟨i⟩)
        omega
      simpa only [he,h,zero_add] using hq₀
    by_cases hq : #X - q < Fintype.card D
    · rw [Nat.choose_eq_zero_of_lt hq]; exact Nat.zero_le _
    obtain ⟨i⟩ := Fintype.card_pos_iff.mp (Nat.pos_of_ne_zero he)
    obtain ⟨j,hj,hmax⟩ := exists_max_image X (fun y => ν (v y i)) (card_pos.mp (by omega))
    have hu := ih _ (erase_ssubset hj) (proj v i j) (by rw [card_erase_of_mem hj]; omega)
    have hw := ih _ (erase_ssubset hj) v (by rw [card_erase_of_mem hj]; omega)
    have hf := Nat.add_le_add (hu.trans (with_pivot hj hmax)) (hw.trans (without j))
    rw [card_filter_add_card_filter_not,card_erase_of_mem hj] at hf
    have hq' : #X - q = (#X - 1 - q).succ := by omega
    rw [hq',lower_dimension i,Nat.choose_succ_succ]
    rwa [lower_dimension i] at hf

lemma incidence {I J : Type*} (s : Finset I) (t : Finset J) (P : I → J → Prop)
    [∀ i j, Decidable (P i j)] :
    ∑ i ∈ s, #(t.filter (P i)) = ∑ j ∈ t, #(s.filter (fun i => P i j)) := by
  simpa only [sum_boole,Nat.cast_id] using
    (sum_comm (s:=s) (t:=t) (f:=fun i j => if P i j then 1 else (0 : ℕ)))

lemma fixed (hq : q < #X) (i : D) {j : E} (hj : j ∈ X)
    (hmax : ∀ y ∈ X, ν (v y i) ≤ ν (v j i)) :
    (#X - 1 - q).choose (Fintype.card D - 1) ≤ #((rich ν v X q).filter (j ∈ ·)) := by
  have h := large ν (proj v i j) (X.erase j) q (by rw [card_erase_of_mem hj]; omega)
  rw [card_erase_of_mem hj] at h
  rw [lower_dimension i,Nat.add_sub_cancel]
  exact h.trans (with_pivot hj hmax)

lemma affine (hq : q < #X) :
    #X * (#X - 1 - q).choose (Fintype.card D) ≤
    #(rich ν (lift v) X q) * (Fintype.card D + 1) := by
  let A := rich ν (lift v) X q
  have hs (j : E) (hj : j ∈ X) :
      (#X - 1 - q).choose (Fintype.card D) ≤ #(A.filter (j ∈ ·)) := by
    simpa only [Fintype.card_option,Nat.add_sub_cancel] using
      fixed ν (lift v) X q hq none hj (fun _ _ => le_rfl)
  have h := sum_le_sum hs
  rw [incidence X A (fun j S => j ∈ S)] at h
  have hf (S : Finset E) (hm : S ∈ A) : #(X.filter (fun j => j ∈ S)) = Fintype.card D + 1 := by
    obtain ⟨⟨ht,hc⟩,_⟩ := (rich_iff _ _ _ _ _).mp hm
    have he : X.filter (fun j => j ∈ S) = S := by
      ext x
      exact mem_filter.trans ⟨fun hx => hx.2,fun hx => ⟨ht hx,hx⟩⟩
    rw [he,hc,Fintype.card_option]
  rw [sum_congr rfl hf] at h
  simpa only [sum_const,smul_eq_mul] using h

end Pivot

end ValuedHulls
