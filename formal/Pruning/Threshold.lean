import Pruning.Assemble

/-! Payment down to one mass threshold; there is at most one gain per path. -/
open Finset
namespace Pruning
set_option maxHeartbeats 1200000

open scoped Classical
variable {I X : Type} [Fintype I] [Fintype X]

theorem threshold {B m : ℝ} (hb : 1 ≤ B) (hm : 0 < m)
    {K b : ℕ} (hK : (b : ℝ) ≤ K * B)
    (D : List (X → I)) {μ : X → ℝ} (hp : ∀ x, 0 ≤ μ x)
    (hw : width b D μ) (ht : mass μ univ ≤ K * m) :
    ∃ L : Mix (X → ℝ), Pulse B (fun _ => m) μ L ∧
      L.all (fun ν => (∀ x, due (2*K) D ν x ≤ m) ∧ width (2*K) (D.take 1) ν) := by
  induction D generalizing μ with
  | nil =>
    refine ⟨.sure μ,quiet hp hb (fun _ => hm.le),?_,True.intro⟩
    intro x
    rw [due_zero]
    exact hm.le
  | cons d ds ih =>
    rw [width] at hw
    let p := weights d μ
    have hpn (i : I) : 0 ≤ p i := mass_pos (cut_pos hp i) univ
    have sum : ∑ i, p i = mass μ univ := mass_cut d μ univ
    have hpi (i : I) : p i ≤ K*m := (single_le_sum (f:=p) (fun i _ => hpn i) (mem_univ i)).trans (sum.le.trans ht)
    obtain ⟨G,hg,g1,g2⟩ := cap_law K hb hm p hpn
      ((Nat.cast_le.mpr hw.1).trans hK) (sum.le.trans ht)
    let gain i : ℝ := if p i ≤ m then 1 else B
    let u (i : I) (_ : X) : ℝ := if p i ≤ m then 0 else m
    let Q (i : I) (v : X → ℝ) := ∀ x, due (2*K) ds v x ≤ if p i ≤ m then p i else m
    have children (i : I) : ∃ L : Mix (X → ℝ),
        Pulse (gain i) (u i) (cut d μ i) L ∧ L.all (Q i) := by
      by_cases e : p i ≤ m
      · refine ⟨.sure (cut d μ i),quiet (cut_pos hp i) ?_ ?_,?_⟩
        · simp [gain,e]
        · simp [u,e]
        · intro x
          rw [if_pos e]
          exact mass_le (cut_pos hp i) _
      obtain ⟨L,hL,w⟩ := ih (cut_pos hp i) (hw.2 i) (hpi i)
      refine ⟨L,by simpa [gain,u,e] using hL,Mix.mono w ?_⟩
      intro v hv x
      rw [if_neg e]
      exact hv.1 x
    refine assemble hp hg (fun _ h => h.nn) g1 g2 ?_ ?_ children ?_
    · intro g h i
      unfold gain
      split
      · rw [mul_one]
        exact h.gain i
      exact mul_le_of_le_one_left (zero_le_one.trans hb) (h.heavy i (lt_of_not_ge ‹_›))
    · intro g h x s
      let i := d x
      by_cases e : p i ≤ m
      · simp only [u,show p (d x) ≤ m from e,if_true,add_zero]
        refine le_trans ?_ (le_add_of_nonneg_left (mass_pos (cut_pos hp _) _))
        exact (mul_le_mul_of_nonneg_left (mass_le (cut_pos hp _) _) (h.nn _)).trans (h.light i e)
      simp only [u,show ¬ p (d x) ≤ m from e,if_false]
      exact mul_le_of_le_one_left (add_nonneg (mass_pos (cut_pos hp _) _) hm.le)
        (h.heavy i (lt_of_not_ge e))
    · intro g h v hv hQ
      have hr : #(alive (weights d (pack d g v))) ≤ 2*K := by
        refine le_trans (card_le_card ?_) h.sup
        intro i hi
        have he := (mem_filter.mp hi).2
        refine mem_filter.mpr ⟨mem_univ _,(weights_mono d hp (pack_good h.nn hv) he).ne',?_⟩
        intro hz
        simp [weights,mass,cut_pack g hv,hz] at he
      refine ⟨?_,hr,fun _ => True.intro⟩
      intro x
      rw [due_ok hr,show cut d (pack d g v) (d x) = _ from funext (cut_pack g hv (d x))]
      refine (due_scaled (fun y => (hv (d x) y).1) (h.nn _) _ _ _).trans ?_
      refine (mul_le_mul_of_nonneg_left (hQ (d x) x) (h.nn _)).trans ?_
      split
      · exact h.light _ ‹_›
      exact mul_le_of_le_one_left hm.le (h.heavy _ (lt_of_not_ge ‹_›))

end Pruning
