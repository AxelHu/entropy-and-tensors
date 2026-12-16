import AssignedGaps.Frame

/-! Simultaneous high-density schedules on two clocks with a forbidden sparse set on each. -/
open Finset
namespace AssignedGaps
set_option maxHeartbeats 1200000

noncomputable section
open scoped Classical

theorem frame_supply {r : ℕ → ℝ} {J : ℕ} {R : ℤ}
    (hr : ∀ i, 0 ≤ r i) (A : Arcs r J R) (hR : 4 < R)
    {p a : ℕ} (hp : p.Prime) (ha : 0 < a) (hap : a < p)
    (hζ : (1:ℝ)/p ≤ A.ζ)
    {q : ℕ → ℤ} {T U : Times} (hT : Spaced T R) (hU : Spaced U R)
    (i : ℕ) (hi : i < J) :
    ∃ S : Times, S ⊆ frameSet A ((a:ℝ)/p) q T U i ∧ Fits S (r i) ((p:ℝ)+R+1) := by
  have hpp : 0 < (p:ℝ) := by exact_mod_cast hp.pos
  have hρ : 0 ≤ r i * R / ((R:ℝ)-4) := by
    have hR' : 4 < (R:ℝ) := by exact_mod_cast hR
    exact div_nonneg (mul_nonneg (hr i) (by linarith)) (by linarith)
  have hu : A.s i + A.w i ≤ 1 := by linarith [A.right i hi,A.pos]
  have hu' : r i * R / ((R:ℝ)-4) ≤ 1 := by linarith [A.left i,A.pos,A.width i]
  apply fill_head hR hT hU (hr i) _ hpp.le
  apply all_windows hp.pos hρ hu'
  intro x
  refine le_trans ?_ (full_period hp ha hap x (A.left i) hu)
  rw [A.width]
  linarith [(div_le_iff₀ hpp).mp hζ]

theorem head {r : ℕ → ℝ} {J : ℕ} {R : ℤ}
    (hR : 4 < R) (hr : ∀ i, 0 ≤ r i)
    (hs : (∑ i ∈ range J, r i) * R < (R:ℝ)-4) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (q : ℕ → ℤ) (T U : Times), Spaced T R → Spaced U R →
    ∃ W : ℕ → Times,
       (∀ i < J, Fits (W i) (r i) C) ∧
       (∀ i j, i < j → j < J → ∀ x ∈ W i, ∀ y ∈ W j,
          2 ≤ |x-y| ∧ 2 ≤ |(x-q i)-(y-q j)|) ∧
       (∀ i < J, ∀ x ∈ W i, x ∉ T ∧ ∀ y ∈ U, 2 ≤ |(x-q i)-y|) := by
  obtain ⟨A⟩ := arcs hR hr hs
  have hR0 : 0 < R := by omega
  have hR' : 0 < (R:ℝ) := by exact_mod_cast hR0
  let η := A.ζ/(R+2)
  have hp : 0 < η := div_pos A.pos (by positivity)
  have he : η*(R+2) = A.ζ := div_mul_cancel₀ _ (by positivity)
  obtain ⟨p,hpr,hpc,hq⟩ := simultaneous J hp
  refine ⟨(p:ℝ)+R+1,by positivity,?_⟩
  intro q T U hT hU
  obtain ⟨a,ha,hap,hα,hQ⟩ := hq q
  let α := (a:ℝ)/p
  have hα' : 0 < α := by unfold α;have := hpr.pos;positivity
  have hζ : (1:ℝ)/p ≤ A.ζ := by linarith [mul_pos hp hR']
  have hlt : α*(R+1) < A.ζ := by
    have hh : α < η := hα
    linarith [mul_lt_mul_of_pos_right hh hR']
  have hQ' : ∀ i < J, ∃ n : ℤ, |α*q i-n| < α+A.ζ-α*R := by
    intro i hi
    obtain ⟨n,hn⟩ := hQ i hi
    refine ⟨n,hn.trans ?_⟩
    have hh : α < η := hα
    linarith [mul_lt_mul_of_pos_right hh hR']
  have hf := frame_supply hr A hR hpr ha hap hζ (q:=q) hT hU
  let W (i : ℕ) := if h : i < J then (hf i h).choose else ∅
  have hw (i) (hi : i < J) :
      W i ⊆ frameSet A α q T U i ∧ Fits (W i) (r i) ((p:ℝ)+R+1) := by
    unfold W;rw [dif_pos hi];exact (hf i hi).choose_spec
  refine ⟨W,fun i hi => (hw i hi).2,?_,?_⟩
  · intro i j hij hj x hx y hy
    exact frame_compat A T U hR0 hα' hlt hQ' hij hj
      ((hw i (lt_trans hij hj)).1 hx) ((hw j hj).1 hy)
  · intro i hi x hx
    obtain ⟨_,ht,hu,hl,hv⟩ := (hw i hi).1 hx
    refine ⟨ht,?_⟩
    intro y hy
    apply le_of_not_gt;intro hh
    have := abs_lt.mp hh
    have h : y = x-q i ∨ y = x-q i-1 ∨ y = x-q i+1 := by omega
    rcases h with rfl|rfl|rfl <;> contradiction
end

end AssignedGaps
