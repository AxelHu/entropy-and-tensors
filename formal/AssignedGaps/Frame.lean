import AssignedGaps.SeedWindows

/-! A family of disjoint circular arcs with prescribed capacities and margins. -/
open Finset
namespace AssignedGaps
set_option maxHeartbeats 1200000

noncomputable section

structure Arcs (r : ℕ → ℝ) (J : ℕ) (R : ℤ) where
  ζ : ℝ
  s : ℕ → ℝ
  w : ℕ → ℝ
  pos : 0 < ζ
  left : ∀ i, 0 ≤ s i
  width : ∀ i, w i = r i*R/((R:ℝ)-4)+ζ
  disj : ∀ i j, i < j → s i+w i+5*ζ ≤ s j
  right : ∀ i < J, s i+w i+5*ζ ≤ 1

theorem arcs {r : ℕ → ℝ} {J : ℕ} {R : ℤ}
    (hR : 4 < R) (hr : ∀ i, 0 ≤ r i)
    (hs : (∑ i ∈ range J, r i) * R < (R:ℝ)-4) : Nonempty (Arcs r J R) := by
  have hp : 0 < (R:ℝ)-4 := sub_pos.mpr (by exact_mod_cast hR)
  let f (i : ℕ) := r i*R/((R:ℝ)-4)
  have hn i : 0 ≤ f i := div_nonneg (mul_nonneg (hr i) (by linarith)) hp.le
  have hu : ∑ i ∈ range J, f i < 1 := by
    have hh := (div_lt_one hp).mpr hs
    simpa only [f,div_eq_mul_inv,sum_mul] using hh
  let c := 1-∑ i ∈ range J, f i
  let ζ := c / (6*(J+1:ℝ))
  have he : 0 < ζ := div_pos (sub_pos.mpr hu) (by positivity)
  have heq : ζ*(6*(J+1:ℝ)) = c := div_mul_cancel₀ _ (by positivity)
  let s (i : ℕ) := ∑ k ∈ range i, (f k+6*ζ)
  have hs' : Monotone s := by
    intro i j h
    exact sum_le_sum_of_subset_of_nonneg (range_mono h) (fun k _ _ => by linarith [hn k])
  have hstep (i : ℕ) : s i+(f i+ζ)+5*ζ = s (i+1) := by
    unfold s;rw [sum_range_succ];ring
  refine ⟨ζ,s,fun i => f i+ζ,he,?_,fun i => rfl,?_,?_⟩
  · intro i;exact sum_nonneg fun k _ => by linarith [hn k]
  · intro i j h;rw [hstep];exact hs' h
  · intro i h;rw [hstep]
    refine (hs' h).trans ?_
    unfold s;rw [sum_add_distrib,sum_const,card_range,nsmul_eq_mul]
    unfold c at heq;linarith

def frameSet {r : ℕ → ℝ} {J : ℕ} {R : ℤ}
    (A : Arcs r J R) (α : ℝ) (q : ℕ → ℤ) (T U : Times) (i : ℕ) : Times :=
   field (seeds α (A.s i) (A.w i)) T U R (q i)

theorem frame_compat {r : ℕ → ℝ} {J : ℕ} {R : ℤ}
    (A : Arcs r J R) {α : ℝ} {q : ℕ → ℤ} (T U : Times)
    (hR : 0 < R) (hα : 0 < α) (hα' : α*(R+1) < A.ζ)
    (hq : ∀ i < J, ∃ n : ℤ, |α*q i-n| < α+A.ζ-α*R)
    {i j : ℕ} (hi : i < j) (hj : j < J)
    {x y : ℤ} (hx : x ∈ frameSet A α q T U i) (hy : y ∈ frameSet A α q T U j) :
    2 ≤ |x-y| ∧ 2 ≤ |(x-q i)-(y-q j)| := by
  have hi' : i < J := lt_trans hi hj
  have hx' := field_arc hα hα' hR (hq i hi') hx
  have hy' := field_arc hα hα' hR (hq j hj) hy
  have h₁ : α < A.ζ := by
    have hp : 0 < (R:ℝ) := by exact_mod_cast hR
    linarith [mul_pos hα hp]
  exact ⟨separated_arcs hα h₁ (A.left i) (A.disj i j hi) (A.right j hj) hx'.1 hy'.1,
    separated_arcs hα h₁ (A.left i) (A.disj i j hi) (A.right j hj) hx'.2 hy'.2⟩
end

end AssignedGaps
