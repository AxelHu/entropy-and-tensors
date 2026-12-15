import PlaneDiameter.Hemisphere

/-! Select three cyclically ordered contacts and bound all three angular gaps. -/
noncomputable section
open Finset Set Complex
open scoped Real
namespace PlaneDiameter
set_option maxHeartbeats 1800000
variable {ι κ τ : Type} [Fintype ι] [Fintype κ] [Fintype τ]

structure Tripod (x : ι → ℂ) (c : ℂ) (r b g l h : ℝ) : Prop where
  low : ∃ i, c-x i = spoke (g+l) r
  mid : ∃ i, c-x i = spoke g r
  high : ∃ i, c-x i = spoke (g+h) r
  gap₀ : -l ≤ π-2*b
  gap₁ : h ≤ π-2*b
  gap₂ : 2*π+l-h ≤ π-2*b

lemma tripod {x : ι → ℂ} {c : ℂ} {r b : ℝ}
    (hx : ∀ i j, dist (x i) (x j) ≤ 1)
    (hc : LeastDisk x c r) (hr : 0<r) (hb : b ∈ Set.Icc (0:ℝ) (π/2))
    (hh : 2*r*Real.cos b = 1) :
    ∃ g l h, Tripod x c r b g l h := by
  classical
  obtain ⟨o,ho⟩ := hc.opt c
  let g := (c-x o).arg
  let a := fun i => (turn (-g)*(c-x i)).arg
  let U := Finset.univ.filter (fun i => dist c (x i) = r)
  have uo : o∈U := Finset.mem_filter.mpr ⟨Finset.mem_univ _,(hc.mem o).antisymm ho⟩
  have ao : a o = 0 := first_angle
  have rep (i : ι) (hi : i∈U) : c-x i = spoke (g+a i) r := by
    have he := (Finset.mem_filter.mp hi).2
    rw [dist_eq_norm] at he
    exact he ▸ spoke_repr (c-x i) g
  have ro := rep o uo
  rw [ao,add_zero] at ro
  obtain ⟨k,hk,hl⟩ := Finset.exists_min_image U a ⟨o,uo⟩
  obtain ⟨m,hm,hu⟩ := Finset.exists_max_image U a ⟨o,uo⟩
  have width : π ≤ a m - a k := by
    apply width_half hc hr (g:=g)
    intro i hi
    have hi' : i ∈ U := Finset.mem_filter.mpr ⟨Finset.mem_univ _,hi⟩
    exact ⟨a i,rep i hi',hl i hi',hu i hi'⟩
  have test {i j : ι} {v w : ℝ} (hi : c-x i = spoke v r)
      (hj : c-x j = spoke w r) (hg : |v-w|≤π) : |v-w| ≤ π-2*b := by
    apply spoke_gap hr hb hh hg
    rw [←hi,←hj,show c-x i - (c-x j)=x j-x i by abel,← dist_eq_norm]
    exact hx _ _
  have h1 (i : ι) (hi : i ∈ U) : |a i| ≤ π-2*b := by
    simpa only [add_sub_cancel_left] using
      test (rep i hi) ro (by rw [add_sub_cancel_left]; exact abs_arg_le_pi _)
  have hk' : c-x k = spoke (g+a k + 2*π) r := by rw [rep k hk,spoke,spoke,turn_period]
  have h2 := test hk' (rep m hm) (by
    rw [abs_le]
    constructor <;> linarith [hb.1,(abs_le.mp (h1 k hk)).1,(abs_le.mp (h1 m hm)).2])
  exact ⟨g,a k,a m,⟨k,rep k hk⟩,⟨o,ro⟩,⟨m,rep m hm⟩,
    (neg_le_abs _).trans (h1 k hk),(le_abs_self _).trans (h1 m hm),
    by linarith [(le_abs_self _).trans h2]⟩
