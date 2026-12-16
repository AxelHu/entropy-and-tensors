import SparseMarkers.Prefix

/-! Every point either has zero observation or is accounted for by a first discrepancy. -/
open Finset
namespace SparseMarkers
set_option maxHeartbeats 1200000

noncomputable section

inductive Exit (z : E) : Prop
  | neg (l : ℕ) (small : |Q z| ≤ 2*r^(3*l)) (h : Q z ≤ -(r^(3*l)/40))
  | pos (l : ℕ) (m : Mark l) (small : |Q z| ≤ 2*r^(3*l)) (h : r^(3*l)/40 ≤ Q z)
  | special (l : ℕ) (m : Mark l) (u : E) (hu : u ∈ K) (e : z=U l u)

lemma low_digit {l : ℕ} (hl : Mark l) : ξ l ≤ r := by
  have hn := del_nonneg hl; unfold Δ at hn; linarith

lemma high_digit {l : ℕ} (hl : ¬ Mark l) : 1-r ≤ ξ l := by
  rw [xi_rec l,bit_zero hl]
  linarith [mul_nonneg rp.le (xib (l+1)).1]

lemma has_exit {z : E} (hz : z ∈ K) (ne : ¬ Exit z) (l : ℕ) :
    ∃ u ∈ K, z=P l u := by
  induction l with
  | zero => exact ⟨z,hz,(P0 z).symm⟩
  | succ l ih =>
    obtain ⟨u,hu,e⟩ := ih
    have hq := PQ l hu
    subst z
    by_cases h : Mark l
    · have hb := low_digit h
      rcases K_cases hu with ⟨t,ht,hu⟩|⟨t,ht,hu⟩|⟨t,ht,hu⟩|⟨t,ht,hu⟩
      · exact ⟨t,ht,by rw [Ps,bit_one h,sub_self,hu]⟩
      · apply False.elim ∘ ne
        refine Exit.pos l h hq (pos_exit (K_apply mA1 ht) l ?_ |>.trans_eq ?_)
        · have xt := (K_sub ht).1
          dsimp [A,r] at *
          linarith
        · rw [hu]
      · exact False.elim (ne (.special l h t ht (by rw [← hu];rfl)))
      · apply False.elim ∘ ne
        refine Exit.pos l h hq ?_
        rw [←hu]
        apply pos_exit (K_apply mH ht)
        have e := Bx (1/2) (K_sub ht)
        dsimp [H,B,γ,r] at e hb ⊢
        linarith
    · have hb := high_digit h
      rcases K_cases hu with ⟨t,ht,hu⟩|⟨t,ht,hu⟩|⟨t,ht,hu⟩|⟨t,ht,hu⟩
      · apply False.elim ∘ ne
        refine Exit.neg l hq ?_
        rw [←hu]
        apply neg_exit (K_apply mA0 ht)
        have xt := (K_sub ht).1
        dsimp [A,r] at hb ⊢
        linarith
      · exact ⟨t,ht,by rw [Ps,bit_zero h,sub_zero,hu]⟩
      · apply False.elim ∘ ne
        refine Exit.neg l hq ?_
        rw [←hu]
        apply neg_exit (K_apply mG ht)
        have e := Bx r (K_sub ht)
        dsimp [G,B,γ,r] at e hb ⊢
        linarith
      · apply False.elim ∘ ne
        refine Exit.neg l hq ?_
        rw [←hu]
        apply neg_exit (K_apply mH ht)
        have e := Bx (1/2) (K_sub ht)
        dsimp [H,B,γ,r] at e hb ⊢
        linarith

lemma classify {z : E} (hz : z ∈ K) : Q z = 0 ∨ Exit z := by
  by_cases h : Exit z
  · exact Or.inr h
  left
  by_contra hq
  obtain ⟨l,hl⟩ := exists_pow_lt_of_lt_one (half_pos (abs_pos.mpr hq)) rl
  obtain ⟨u,hu,e⟩ := has_exit hz h l
  have hn := PQ l hu
  rw [←e] at hn
  linarith [pm (show l ≤ 3*l by omega)]

lemma ordinary_reserve {Q' : ℝ} {l : ℕ} (h : r^(3*l)/40 ≤ Q') :
    r^(6*l+2) ≤ |Q'| := by
  have g := pm (show 3*l+1 ≤ 6*l+2 by omega)
  rw [pow_succ r (3*l)] at g
  refine g.trans (le_trans ?_ (h.trans (le_abs_self Q')))
  exact (by rw [div_eq_mul_inv]; apply mul_le_mul_of_nonneg_left _ (pw _).le; norm_num [r])

lemma first_split {z : E} (hz : z ∈ K) : |Q z| ≤ 2*r^9 ∨ Q z ≤ -(r^6/40) := by
  rcases classify hz with e|e
  · left;rw [e,abs_zero];linarith [pw 9]
  cases e with
  | neg l small he =>
    by_cases h : 3 ≤ l
    · left; linarith [pm (show 9 ≤ 3*l by omega)]
    · right; linarith [pm (show 3*l ≤ 6 by omega)]
  | pos l m small _ =>
    have := mark_min m
    left; linarith [pm (show 9 ≤ 3*l by omega)]
  | special l m u hu e =>
    have := mark_min m
    left;rw [e];unfold U;linarith [PQ l (K_apply mG hu),pm (show 9 ≤ 3*l by omega)]
end

end SparseMarkers
