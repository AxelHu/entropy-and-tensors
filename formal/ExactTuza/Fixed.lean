import ExactTuza.Knots

/-! Exact ground-set maximum with a prescribed binomial number of pairs, including critical hypergraphs. No bound on the ratio of the large-side cap to the core size. -/
noncomputable section
namespace ExactTuza
open Finset ExtremeBalls
open scoped Classical

open ToleranceClocks
variable {ι V : Type} [DecidableEq V] {a b n : ℕ}

theorem Sys.support_line (s : Sys ι V a b) (hb : 2 ≤ b) (hn : threshold b ≤ n) (ha : n ≤ a) :
    s.objective (↑(liftSize n b)-a) ≤ total (liftSize n b) b n ∧
    (s.objective (↑(liftSize n b)-a) = total (liftSize n b) b n ↔ s.Standard n) := by
  let r := liftSize n b
  have he : n ≤ r := Nat.le_add_right _ _
  have hr := ready hb (hn.trans he)
  have hv : 3*(threshold b:ℝ) ≤ 4*(a+((r:ℝ)-a)) := by
    have h : (threshold b:ℝ) ≤ r := by exact_mod_cast hn.trans he
    linarith [Nat.cast_nonneg (α:=ℝ) r]
  have hx (j : ℕ) := knot_peak hr (lift_peak n hb) j a
  have hc : Ceiling a b (↑r-a) (total r b n) := fun j _ _ => (hx j).1
  have ht := s.signed hb (hn.trans ha) hv hc
  refine ⟨ht.1,ht.2.trans ?_⟩
  constructor
  · rintro ⟨j,hs,hj⟩
    rwa [← (hx j).2 hj]
  exact fun hs => ⟨n,hs,knot_value he a b⟩

theorem Sys.fixed_count (s : Sys ι V a b) (hb : 2 ≤ b) (hn : threshold b ≤ n)
    (ha : n ≤ a) (hi : #s.I = (n+b).choose b) :
    #s.space ≤ total a b n ∧ (#s.space = total a b n ↔ s.Standard n) := by
  let r := liftSize n b
  have he : n ≤ r := Nat.le_add_right _ _
  have hv : (total r b n:ℝ) = total a b n + ((r:ℝ)-a)* #s.I := by
    rw [hi,← knot_value he a b,← price_zero ha]
    unfold price; ring
  have ht := s.support_line hb hn ha
  change s.objective (↑r-a) ≤ (total r b n:ℝ) ∧
    (s.objective (↑r-a) = (total r b n:ℝ) ↔ _) at ht
  rwa [hv,objective,add_le_add_iff_right,add_left_inj,Nat.cast_le,Nat.cast_inj] at ht

theorem fixed_attained (hb : 2 ≤ b) (hn : threshold b ≤ n) (ha : n ≤ a) :
    ∃ (ι V : Type) (_ : DecidableEq V) (s : Sys ι V a b),
      Critical b s.I s.B ∧ (∀ i ∈ s.I, #(s.B i) = a) ∧ s.space = s.I.biUnion s.B ∧
      #s.I = (n+b).choose b ∧ #s.space = total a b n := by
  have hp : 1 ≤ n := by have := (ready hb hn).ap; omega
  obtain ⟨ι,V,_,s,hc,he,hs,hv⟩ := realize b (↑(liftSize n b)-a) hp ha
  rw [knot_value (show n ≤ liftSize n b from Nat.le_add_right _ _)] at hv
  have hg := (s.support_line hb hn ha).2.mp hv
  exact ⟨_,_,_,s,hc,he,hs,hg.1.rows,(s.fixed_count hb hn ha hg.1.rows).2.mpr hg⟩

#print axioms Sys.fixed_count
#print axioms fixed_attained

end ExactTuza
