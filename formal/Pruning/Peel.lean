import Pruning.Threshold

/-! Split at the first overfull cell on each path, stopping before a second possible gain. -/
open Finset
namespace Pruning
set_option maxHeartbeats 1200000

open scoped Classical
variable {I X : Type} [Fintype I] [Fintype X]

theorem peel {B : ℝ} (hb : 1 ≤ B) {K b : ℕ} (hk : 0 < (K : ℝ))
    (hK : (b : ℝ) ≤ K * B) (D : List (X → I))
    {μ : X → ℝ} (hp : ∀ x, 0 ≤ μ x) (hw : width b D μ)
    (n : ℕ) (h0 : width (2*K) (D.take n) μ) :
    ∃ L : Mix (X → ℝ), Pulse B (fun x => due (2*K) D μ x / K) μ L ∧
      L.all (fun ν => (∀ x, due (2*K) D ν x ≤ due (2*K) D μ x / K) ∧
        width (2*K) (D.take (n+1)) ν) := by
  induction D generalizing μ n with
  | nil =>
    simp only [List.take_nil,due_zero,zero_div]
    exact ⟨.sure μ,quiet hp hb (fun _ => le_rfl),fun _ => le_rfl,True.intro⟩
  | cons d ds ih =>
    rw [width] at hw
    by_cases e : #(alive (weights d μ)) ≤ 2*K
    · let j := n-1
      have hj (i : I) : width (2*K) (ds.take j) (cut d μ i) := by
        cases n with
        | zero => exact True.intro
        | succ n => exact h0.2 i
      have children (i : I) := ih (cut_pos hp i) (hw.2 i) j (hj i)
      let P := fun g : I → ℝ => g = (fun _ => 1)
      have hg : (Mix.sure (fun _ : I => (1:ℝ))).all P := rfl
      refine assemble hp hg ?_ (fun _ => rfl) (fun _ _ _ => (one_mul _).le) ?_ ?_ children ?_
      · rintro g rfl i
        exact zero_le_one
      · rintro g rfl i
        exact (one_mul _).le
      · rintro g rfl x s
        rw [due_ok e,one_mul]
      · rintro g rfl v hv hQ
        have hg' (i : I) : (0:ℝ) ≤ (fun _ : I => (1:ℝ)) i := zero_le_one
        have hr := (root_mono hp (pack_good hg' hv) d).trans e
        have hcut (i : I) : cut d (pack d (fun _ => 1) v) i = v i :=
          funext fun x => (cut_pack _ hv i x).trans (one_mul _)
        constructor
        · intro x
          rw [due_ok hr,due_ok e,hcut]
          exact (hQ _).1 x
        · refine ⟨hr,fun i => ?_⟩
          rw [hcut]
          have hi := (hQ i).2
          cases n with
          | zero => exact True.intro
          | succ n => exact hi
    have hn : n = 0 := by
      cases n with
      | zero => rfl
      | succ n => exact False.elim (e h0.1)
    subst n
    obtain ⟨i,hi⟩ := card_pos.mp (Nat.zero_lt_of_lt (lt_of_not_ge e))
    have he := (mem_filter.mp hi).2
    have hmu : 0 < mass μ univ := by
      rw [← mass_cut d μ univ]
      exact he.trans_le (single_le_sum (f:=weights d μ) (fun i _ =>
        mass_pos (cut_pos hp i) univ) (mem_univ i))
    simp only [due_bad e]
    exact threshold hb (div_pos hmu hk) hK (d::ds) hp hw
      (by rw [mul_div_cancel₀ _ hk.ne'])

end Pruning
