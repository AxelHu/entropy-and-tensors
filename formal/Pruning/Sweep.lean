import Pruning.Update

/-! A complete sweep over a finite set of observations. -/
open Finset
namespace Pruning
set_option maxHeartbeats 1200000

open scoped Classical
variable {I X : Type} [Fintype I] [Fintype X]
variable {J : Type}

theorem sweep {A : ℝ} {B : J → ℝ} (hb : ∀ j, 1 ≤ B j) {K : ℕ} {b : J → ℕ}
    (hk : 0 < (K : ℝ)) (hK : ∀ j, (b j : ℝ) ≤ K * B j)
    (D : J → List (X → I)) {μ : X → ℝ} (hp : ∀ x, 0 ≤ μ x)
    (hw : ∀ j, width (b j) (D j) μ) {L : Mix (X → ℝ)}
    (hL : Clean A μ L) (n : ℕ) (wn : ∀ j, L.all (width (2*K) ((D j).take n)))
    (c p : X → ℝ) (hn : ∀ x, 0 ≤ p x) (ht : ∀ x, c x + c x ≤ p x * K)
    (hd : ∀ j x, debt (2*K) (D j) L x ≤ c x)
    (s : Finset J) (hs : ∀ x, #s * p x ≤ c x) :
    ∃ R : Mix (X → ℝ), Clean ((∏ j ∈ s, B j)*A) μ R ∧
      (∀ j, R.all (width (2*K) ((D j).take n))) ∧
      (∀ j ∈ s, R.all (width (2*K) ((D j).take (n+1)))) ∧
      (∀ j x, debt (2*K) (D j) R x ≤ c x + #s * p x) ∧
      (∀ j ∈ s, ∀ x, debt (2*K) (D j) R x ≤ #s * p x) ∧
      (∀ x U, probe R x U ≤ probe L x U + #s * p x) := by
  induction s using Finset.induction_on with
  | empty =>
    refine ⟨L,by simpa using hL,wn,by simp,?_,by simp,by simp⟩
    simpa using hd
  | @insert i s hi ih =>
    have hsm (x : X) : #s * p x ≤ c x := by
      refine le_trans ?_ (hs x)
      exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (card_le_card (subset_insert i s))) (hn x)
    obtain ⟨U,zU,wU,aU,dU,gU,eU⟩ := ih hsm
    obtain ⟨R,zR,aR,wR,rR⟩ := update (hb i) hk (hK i) (D i) hp (hw i) zU n (wU i)
    have charge x : debt (2*K) (D i) U x / K ≤ p x :=
      (div_le_iff₀ hk).mpr ((dU i x).trans
         ((add_le_add le_rfl (hsm x)).trans (ht x)))
    rw [prod_insert hi,mul_assoc,card_insert_of_notMem hi,Nat.cast_add,Nat.cast_one]
    refine ⟨R,zR,fun j => wR _ (wU j),?_,?_,?_,?_⟩
    · intro j hj
      rcases mem_insert.mp hj with rfl|e
      · exact aR
      exact wR _ (aU j e)
    · intro j x
      refine ((rR x).2.1 (D j)).trans ?_
      exact (add_le_add (dU j x) (charge x)).trans_eq (by ring)
    · intro j hj x
      rcases mem_insert.mp hj with rfl|e
      · refine ((rR x).1.trans (charge x)).trans ?_
        rw [add_mul,one_mul]
        exact le_add_of_nonneg_left (mul_nonneg (Nat.cast_nonneg _) (hn _))
      refine ((rR x).2.1 (D j)).trans ?_
      exact (add_le_add (gU j e x) (charge x)).trans_eq (by ring)
    · intro x T
      refine ((rR x).2.2 T).trans ?_
      exact (add_le_add (eU x T) (charge x)).trans_eq (by ring)

end Pruning
