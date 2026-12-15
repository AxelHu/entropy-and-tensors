import ExteriorEntropy.Linear
import ExteriorEntropy.Bellman
import ExteriorEntropy.Ambient

noncomputable section
namespace ExteriorEntropy
open Finset Function Module ExteriorSieve FactorialThreshold NullWindow
open scoped Classical

variable {K V W : Type} [Field K] [AddCommGroup V] [Module K V]
  [AddCommGroup W] [Module K W] {k h r a d n : ℕ}

variable {s t l : Finset (Submodule K V)} {A S T H U : Submodule K V}
variable [FiniteDimensional K V] [Finite K] {D Q : ℕ} {L : ℝ}

/-- A finite exterior entropy inequality. The logarithm of the family
size is supplied as the integer n plus an explicit reserve. -/
theorem finite_score (hs : uniform s r) (hD : 2 ≤ D)
    (hr : start (k+1) D ≤ r) (hL : 0 ≤ L) (hL' : L ≤ 1)
    (hw : width s+n+2 ≤ Nat.card K^Q)
    (hn : Nat.card K^(pad (k+1) r D Q+n) ≤ s.card) :
    r*score (k+1) D r n L ≤ raw s r (k+1) L := by
  induction k generalizing V n r L with
  | zero => exact one_degree hs hD ((by omega : 1 ≤ 1+3).trans
      ((start_degree 1 D).trans hr)) hL' hn
  | succ k link =>
    have hp := (start_degree _ _).trans hr
    have hr' : start (k+1) D ≤ r-1 := by
      have := (start_step (k+1) D).trans hr
      omega
    induction n using Nat.strong_induction_on generalizing V with
    | h n ih =>
      have hm : 0 < s.card := lt_of_lt_of_le (pow_pos Nat.card_pos _) hn
      by_cases hn' : n = 0
      · rw [hn',score_zero,mul_zero]
        exact raw_pos hs (card_pos.mp hm) (by omega) hL'
      rcases harvest hs hD hr hL hL' hw hn with hh|hh
      · obtain ⟨x,_,hy,hz,hz',hc,_,hwy,hv⟩ := hh
        let Y := reduced x.ker (avoid s x)
        let Z := reduced x.ker (through s x)
        have hwz : width Z + (n-n/D) + 2 ≤ Nat.card K^Q := by
          have h1 := width_cut (through s x) x.ker
          have h2 := width_mono (show through s x ⊆ s from filter_subset ..)
          have h3 : width Z ≤ width s := le_trans (le_trans (Nat.le_add_right _ _) h1.le) h2
          exact (Nat.add_le_add_right (Nat.add_le_add h3 (Nat.sub_le ..)) 2).trans hw
        have hzx := link hz hr' le_rfl zero_le_one hwz hz'
        have hyx : r*score (k+2) D r (n-(r+1)) L ≤ raw Y r (k+2) L := by
          rcases le_total n (r+1) with hn1|hn1
          · rw [Nat.sub_eq_zero_of_le hn1,score_zero,mul_zero]
            have he : Y.Nonempty := card_pos.mp (by
              by_contra! h
              have h0 : Y.card = 0 := by omega
              change s.card ≤ 2*(Nat.card K^r * Y.card) at hc
              rw [h0,mul_zero,mul_zero] at hc
              omega)
            exact raw_pos hy he (by omega) hL'
          exact ih (n-(r+1)) (by omega) hy (by unfold Y;omega)
            (high_size (two_field K) hn1 hn hc)
        apply (bellman hD hr hL hL' (by omega : n ≤ n-(r+1)+(r+1))
          (Nat.sub_le ..)).trans
        exact (add_le_add_left hyx _).trans (pivot_raw (by omega) hwy hv hzx L)
      exact hh

/-- Remove *all* ambient restrictions: up to the unavoidable width
factor, a reserve depending only on the excess rank now suffices. -/
theorem effective_score (hs : uniform s r) (hD : 2 ≤ D)
    (hr : start (k+2) D ≤ r) (hL : 0 ≤ L) (hL' : L ≤ 1)
    (hw : (1 + pressure s r (k+2))*r+n+2 ≤ Nat.card K^Q)
    (hn : (width s+r)*Nat.card K^(pad (k+2) r D Q+n) ≤ r*s.card) :
    r*score (k+2) D r n L ≤ raw s r (k+2) L := by
  have hp := (start_degree _ _).trans hr
  obtain ⟨u,hu,hc,hb⟩ := local_class hs (k := k) (by omega)
  have h1 := Nat.le_of_mul_le_mul_left (hn.trans hc) (by omega)
  have h2 : width u+n+2 ≤ Nat.card K^Q := by omega
  exact (finite_score (fun _ h => hs _ (hu h)) hD hr hL hL' h2 h1).trans
    (raw_mono hs hu (by omega) hL')

end ExteriorEntropy
end
