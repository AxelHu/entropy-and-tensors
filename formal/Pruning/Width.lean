import Pruning.Compose

/-! Equivalent support-only description in terms of prefixes. -/
open Finset
namespace Pruning
set_option maxHeartbeats 1200000

open scoped Classical
variable {I X : Type} [Fintype I] [Fintype X] [DecidableEq I]

def profile (k : ℕ) (D : List (X → I)) (μ : X → ℝ) : Prop :=
    ∀ pre d tail, D = pre ++ d::tail →
      ∀ S : Finset X, (∀ x ∈ S, 0 < μ x) →
        (∀ x ∈ S, ∀ y ∈ S, ∀ f ∈ pre, f x = f y) → #(S.image d) ≤ k

theorem at_root {μ : X → ℝ} (hp : ∀ x, 0 ≤ μ x) (d : X → I) :
    alive (weights d μ) = (alive μ).image d := by
  ext i
  change i ∈ univ.filter _ ↔ _
  simp only [mem_filter,mem_univ,true_and,mem_image]
  constructor
  · intro h
    by_contra! hz
    refine h.not_ge (sum_nonpos ?_)
    intro x _
    by_cases e : d x = i
    · have hf : ¬ 0 < μ x := fun hk => hz x (mem_filter.mpr ⟨mem_univ _,hk⟩) e
      simp [cut,e,le_of_not_gt hf]
    simp [cut,e]
  · rintro ⟨x,hx,rfl⟩
    have hv : 0 < cut d μ (d x) x := by
      simpa [cut] using (mem_filter.mp hx).2
    exact hv.trans_le (single_le_sum (f:=cut d μ (d x))
      (fun i _ => cut_pos hp (d x) i) (mem_univ x))

theorem profile_iff {μ : X → ℝ} (hp : ∀ x, 0 ≤ μ x) {k : ℕ} (D : List (X → I)) :
    profile k D μ ↔ width k D μ := by
  induction D generalizing μ with
  | nil =>
    simp [profile,width]
  | cons d ds ih =>
    rw [width]
    constructor
    · intro h
      constructor
      · rw [at_root hp]
        exact h [] d ds rfl (alive μ) (fun _ hz => (mem_filter.mp hz).2)
          (fun _ _ _ _ _ he => False.elim (List.not_mem_nil he))
      · intro i
        apply (ih (cut_pos hp i)).mp
        intro pre g tail e S hs he
        have hq (x : X) (hx : x ∈ S) : 0 < μ x ∧ d x = i := by
          have hh := hs x hx
          by_cases g : d x = i
          · exact ⟨by simpa [cut,g] using hh,g⟩
          simp [cut,g] at hh
        refine h (d::pre) g tail (by simp [e]) S (fun _ hx => (hq _ hx).1) ?_
        intro x hx y hy f hf
        rcases List.mem_cons.mp hf with rfl|hf
        · exact (hq _ hx).2.trans (hq _ hy).2.symm
        exact he x hx y hy f hf
    · rintro ⟨hq,hw⟩ pre g tail e S hs he
      cases pre with
      | nil =>
        simp only [List.nil_append,List.cons.injEq] at e
        rw [at_root hp,e.1] at hq
        refine (card_le_card (image_mono g ?_)).trans hq
        exact fun x hx => mem_filter.mpr ⟨mem_univ _,hs x hx⟩
      | cons f pre =>
        simp only [List.cons_append,List.cons.injEq] at e
        rcases S.eq_empty_or_nonempty with hz|⟨z,hz⟩
        · simp [hz]
        refine (ih (cut_pos hp (d z))).mpr (hw (d z)) pre g tail e.2 S ?_ ?_
        · intro x hx
          have h : d x = d z := by rw [e.1]; exact he x hx z hz f (List.mem_cons_self ..)
          simpa [cut,h] using hs x hx
        exact fun x hx y hy l hl => he x hx y hy l (List.mem_cons_of_mem _ hl)

end Pruning
