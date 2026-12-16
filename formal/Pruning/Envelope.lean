import Pruning.Rounds
import Pruning.Flatten

/-! One random restriction, with all test sets and all times in its moment bound. -/
open Finset
namespace Pruning
set_option maxHeartbeats 1200000

open scoped Classical
variable {I X : Type} [Fintype I] [Fintype X]
variable {J : Type}

omit [Fintype I] [Fintype X] in
theorem Mix.together {A : Type} {L : Mix A} {P : J → A → Prop}
    (h : ∀ j, L.all (P j)) : L.all (fun x => ∀ j, P j x) := by
  induction L with
  | sure x => exact h
  | flip p hp hp' L R ll rr =>
    exact ⟨ll (fun j => (h j).1),rr (fun j => (h j).2)⟩

variable [Fintype J]
theorem envelope {B : J → ℝ} (hb : ∀ j, 1 ≤ B j) {K : ℕ} {b : J → ℕ}
    (hk : 0 < (K : ℝ)) (hK : ∀ j, (b j : ℝ) ≤ K * B j)
    (D : J → List (X → I)) {μ : X → ℝ} (hp : ∀ x, 0 ≤ μ x)
    (hm : mass μ univ = 1) (hw : ∀ j, width (b j) (D j) μ)
    {q : ℝ} (hq : q = 2 * Fintype.card J / K) (hc : q + q ≤ 1) :
    ∃ L : Mix (X → ℝ), L.all (fun ν => Good μ ν ∧ ∀ j, width (2*K) (D j) ν) ∧
      (∀ x, L.avg (fun ν => ν x) = μ x) ∧
      ∀ x S (t : ℕ), probe L x S ≤ μ x * ((∏ j, B j)^t * mass μ S + q^t) := by
  let n := univ.sup fun j => (D j).length
  obtain ⟨L,hL,w,_,r⟩ := rounds hb hk hK D hp hm hw hq hc n
  have hw' (j : J) := w j
  have hW (j : J) : L.all (width (2*K) (D j)) := by
    have hl : (D j).length ≤ n := le_sup (f:=fun j => (D j).length) (mem_univ j)
    simpa only [List.take_of_length_le hl] using hw' j
  refine ⟨L,Mix.join hL.good (Mix.together (P:=fun j => width (2*K) (D j)) hW),hL.mean,?_⟩
  intro x S t
  have hq0 : 0 ≤ q := by rw [hq];positivity
  rcases le_total t n with h|h
  · exact (r t h x S).trans (mul_le_mul_of_nonneg_left
      (add_le_add le_rfl (sub_le_self _ (pow_nonneg hq0 _))) (hp x))
  have hge : 1 ≤ ∏ j, B j := one_le_prod (fun j _ => hb j)
  exact (probe_cap hL x S).trans (mul_le_mul_of_nonneg_left
    ((mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hge h) (mass_pos hp S)).trans
      (le_add_of_nonneg_right (pow_nonneg hq0 _))) (hp x))

end Pruning
