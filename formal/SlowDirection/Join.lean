import SlowDirection.Maps

/-! Sheared reports can be joined at bounded ambiguity, uniformly in the old prefix. -/
noncomputable section
namespace SlowDirection
open Finset
open scoped Classical

namespace Map

lemma frac_bounds (f : Map) : 0 ≤ f.t-f.T ∧ f.t-f.T ≤ 1 := by
  unfold T
  exact ⟨sub_nonneg.mpr (Int.floor_le _),by linarith [Int.lt_floor_add_one f.t]⟩

lemma old_coeff {f g : Map} (hf : f.good) (hg : g.good) :
    |g.d*f.T-(f.mul g).T| ≤ 1+|g.d|+|g.t| := by
  let x := (f.mul g).t-(f.mul g).T
  let y := f.t-f.T
  have hx : |x| ≤ 1 := by
    rw [abs_of_nonneg (frac_bounds _).1]; exact (frac_bounds _).2
  have hy : |g.d*y| ≤ |g.d| := by
    rw [abs_mul,abs_of_nonneg (frac_bounds _).1]
    exact mul_le_of_le_one_right (abs_nonneg _) (frac_bounds _).2
  rw [show g.d*f.T-(f.mul g).T = x-g.d*y-g.t by
    unfold x y; rw [t_mul hf hg]; ring]
  exact (abs_sub _ _).trans (add_le_add ((abs_sub _ _).trans (add_le_add hx hy)) le_rfl)

lemma new_coeff {f g : Map} (hf : f.good) (hg : g.good) :
    |g.T+g.d*f.t-(f.mul g).T| ≤ 1 := by
  obtain ⟨h₀,h₁⟩ := frac_bounds (f.mul g)
  obtain ⟨h₂,h₃⟩ := frac_bounds g
  rw [t_mul hf hg] at h₀ h₁
  rw [abs_le]
  constructor <;> linarith

lemma same_cell {x y : ℝ} (h : ⌊x⌋ = ⌊y⌋) : |x-y| ≤ 1 := by
  have h₀ := Int.floor_le x
  have h₁ := Int.lt_floor_add_one x
  rw [h] at h₀ h₁
  rw [abs_le]
  constructor <;> linarith [Int.floor_le y,Int.lt_floor_add_one y]

/-- Only the sensitivity to the incoming errors is charged. In particular
no bound involves the old integer shear or the old integer translation. -/
theorem join {f f' g g' : Map}
    (hf : f.good) (hf' : f'.good) (hg : g.good) (hg' : g'.good)
    (ha : g'.a = g.a) (hb : g'.b = g.b)
    (hT : f'.T = f.T) (hS : g'.T = g.T)
    (hR : (f'.mul g').T = (f.mul g).T)
    (hA : ⌊g.A⌋ = ⌊g'.A⌋) (hB : ⌊g.B⌋ = ⌊g'.B⌋)
    (hu : (1+|g.d|+|g.t|) * |(f.A-f'.A)/g.a| ≤ 1)
    (hv : |(f.B-f'.B)/g.b| ≤ 1)
    (hc : |g.d*(f.t-f'.t)*g'.A| ≤ 1) :
    |(f.mul g).A-(f'.mul g').A| ≤ 2 ∧ |(f.mul g).B-(f'.mul g').B| ≤ 5 := by
  have hd : g'.d = g.d := by unfold d; rw [ha,hb]
  have he : |(f.A-f'.A)/g.a| ≤ 1 :=
    (le_mul_of_one_le_left (abs_nonneg _)
       (show 1 ≤ 1+|g.d|+|g.t| by linarith [abs_nonneg g.d,abs_nonneg g.t])).trans hu
  constructor
  · rw [A_mul hf hg,A_mul hf' hg',ha]
    rw [show f.A/g.a+g.A-(f'.A/g.a+g'.A) = (f.A-f'.A)/g.a + (g.A-g'.A) by ring]
    linarith [abs_add_le ((f.A-f'.A)/g.a) (g.A-g'.A),same_cell hA]
  let D := g.d*f.T-(f.mul g).T
  let E := g.T+g.d*f.t-(f.mul g).T
  have hD : |D*((f.A-f'.A)/g.a)| ≤ 1 := by
    rw [abs_mul]
    exact (mul_le_mul_of_nonneg_right (old_coeff hf hg) (abs_nonneg _)).trans hu
  have hE : |E*(g.A-g'.A)| ≤ 1 := by
    rw [abs_mul]
    simpa only [mul_one] using
      mul_le_mul (new_coeff hf hg) (same_cell hA) (abs_nonneg _) zero_le_one
  have eq : (f.mul g).B-(f'.mul g').B =
      ((f.B-f'.B)/g.b + D*((f.A-f'.A)/g.a)) +
       ((g.B-g'.B)+E*(g.A-g'.A)) + g.d*(f.t-f'.t)*g'.A := by
    rw [B_mul hf hg,B_mul hf' hg',ha,hb,hT,hS,hR,hd]
    unfold D E
    ring
  rw [eq]
  refine (abs_add_le _ _).trans ?_
  refine (add_le_add ((abs_add_le _ _).trans
    (add_le_add ((abs_add_le _ _).trans (add_le_add hv hD))
       ((abs_add_le _ _).trans (add_le_add (same_cell hB) hE)))) hc).trans ?_
  norm_num

end Map

end SlowDirection
