import AdditiveGrowth.Radius
import Mathlib.Algebra.Order.Floor.Ring

/-! An auxiliary lattice in a general normed space, needed only for finite-resolution estimates. -/

noncomputable section
namespace AdditiveGrowth
open Finset
open scoped Classical Pointwise

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {D : Type*} [Fintype D] {e : E ≃L[ℝ] (D → ℝ)} {r : ℝ} {N : ℕ}

def expand (e : E ≃L[ℝ] (D → ℝ)) (r : ℝ) (z : D → ℤ) : E :=
  e.symm (fun i => r * z i)

def mesh (e : E ≃L[ℝ] (D → ℝ)) (r : ℝ) := Set.range (expand e r)

def roundTo (e : E ≃L[ℝ] (D → ℝ)) (r : ℝ) (x : E) :=
  expand e r (fun i => ⌊e x i / r⌋)

omit [Fintype D] in
lemma round_mem (x : E) : roundTo e r x ∈ mesh e r :=
  ⟨_,rfl⟩

omit [Fintype D] in
lemma mesh_add {x y : E} (hx : x ∈ mesh e r) (hy : y ∈ mesh e r) :
    x + y ∈ mesh e r := by
  obtain ⟨a,rfl⟩ := hx
  obtain ⟨b,rfl⟩ := hy
  refine ⟨a+b,?_⟩
  unfold expand
  rw [← map_add]
  congr 1
  ext i
  simp [mul_add]

lemma row_bound (hr : 0 < r) (x : ℝ) : |r * ⌊x / r⌋ - x| ≤ r := by
  have h := (le_div_iff₀ hr).mp (Int.floor_le (x/r))
  have h' := (div_lt_iff₀ hr).mp (Int.lt_floor_add_one (x/r))
  rw [abs_le]
  constructor <;> linarith

lemma round_dist (hr : 0 < r) (hn : ‖e.symm.toContinuousLinearMap‖ ≤ (N:ℝ)) (x : E) :
    dist (roundTo e r x) x ≤ (N:ℝ) * r := by
  let v : D → ℝ := fun i => r * ⌊e x i / r⌋
  have hp : dist v (e x) ≤ r := by
    rw [dist_eq_norm,pi_norm_le_iff_of_nonneg hr.le]
    exact fun i => by rw [Real.norm_eq_abs]; exact row_bound hr _
  have h : dist (e.symm v) (e.symm (e x)) ≤ ‖e.symm.toContinuousLinearMap‖ * dist v (e x) :=
    e.symm.lipschitz.dist_le_mul _ _
  rw [e.symm_apply_apply] at h
  exact h.trans (mul_le_mul hn hp dist_nonneg (by positivity))

def palette (e : E ≃L[ℝ] (D → ℝ)) (r : ℝ) (u : E) (M : ℕ) :=
  univ.image (fun a : D → Fin (2*M+1) =>
    expand e r (fun i => ⌊e u i / r⌋ - M + (a i).val))

lemma palette_size (e : E ≃L[ℝ] (D → ℝ)) (r : ℝ) (u : E) (M : ℕ) :
    #(palette e r u M) ≤ (2*M+1) ^ Fintype.card D := by
  refine card_image_le.trans ?_
  simp

lemma row_cover (hr : 0 < r) {x : ℝ} {z : ℤ}
    (h : |r * z - x| ≤ (N:ℝ) * r) :
    ⌊x/r⌋ - N ≤ z ∧ z ≤ ⌊x/r⌋ + N := by
  have h₁ : (z:ℝ) ≤ x / r + (N:ℝ) := by
    rw [← sub_le_iff_le_add,le_div_iff₀ hr]
    linarith [(abs_le.mp h).2]
  have h₂ : x / r ≤ (z:ℝ) + N := by
    rw [div_le_iff₀ hr]
    linarith [(abs_le.mp h).1]
  constructor
  · apply sub_le_iff_le_add.mpr
    exact_mod_cast (Int.floor_le (x/r)).trans h₂
  · rw [← Int.lt_add_one_iff]
    have : (z:ℝ) < (⌊x/r⌋:ℝ) + (N:ℝ) + 1 := by linarith [Int.lt_floor_add_one (x/r)]
    exact_mod_cast this

lemma palette_mem (hr : 0 < r) (hn : ‖e.toContinuousLinearMap‖ ≤ (N:ℝ))
    {T : ℕ} {u x : E} (hx : x ∈ mesh e r) (hd : dist x u ≤ (T:ℝ)*r) :
    x ∈ palette e r u (N*T) := by
  have h : dist (e x) (e u) ≤ ‖e.toContinuousLinearMap‖ * dist x u :=
    e.lipschitz.dist_le_mul _ _
  have h' : dist (e x) (e u) ≤ ((N*T : ℕ):ℝ)*r :=
    (h.trans (mul_le_mul hn hd dist_nonneg (by positivity))).trans_eq
      (by rw [Nat.cast_mul,mul_assoc])
  rw [dist_eq_norm,pi_norm_le_iff_of_nonneg (by positivity)] at h'
  obtain ⟨z,rfl⟩ := hx
  unfold expand at h'
  rw [e.apply_symm_apply] at h'
  have hrow (i : D) := row_cover (N:=N*T) (z:=z i) (x:=e u i) hr
    (by simpa only [Pi.sub_apply,Real.norm_eq_abs] using h' i)
  let a (i : D) : Fin (2*(N*T)+1) :=
    ⟨(z i - (⌊e u i/r⌋ - ↑(N*T:ℕ))).toNat,by have := hrow i; omega⟩
  refine mem_image.mpr ⟨a,mem_univ _,congrArg (expand e r) ?_⟩
  funext i
  dsimp [a]
  have := hrow i
  omega


end AdditiveGrowth
