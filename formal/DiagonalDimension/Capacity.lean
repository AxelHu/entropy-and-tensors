import DiagonalDimension.Keep
import DiagonalDimension.ScaleGain

/-! Revealing selected coordinates of a random rectangular grid costs at most their log lengths. -/
noncomputable section
namespace DiagonalDimension
open Finset
open scoped Classical
open PadicOverlap PadicOverlap.Law
open DiagonalOverlap

variable {I Ω Γ K : Type*} [Fintype I] [Fintype Ω] [Fintype Γ]

lemma box_count {S : Finset I} {x : I → ℤ} {r : I → ℝ}
    (hr : ∀ i ∈ S, 0 ≤ r i) :
    ∃ B : Finset (I → ℤ), (B.card:ℝ) ≤ (∏ i ∈ S, (2*r i+3)) ∧
      ∀ z : I → ℤ, (∀ i ∉ S, z i = x i) → (∀ i ∈ S, |(z i:ℝ)| ≤ r i + 1) → z ∈ B := by
  let n (i : I) := if i ∈ S then 2*⌊r i + 1⌋₊ + 1 else 1
  let lo (i : I) := if i ∈ S then -(⌊r i + 1⌋₊:ℤ) else x i
  refine ⟨box lo n,(box_card lo n).trans ?_,?_⟩
  · have he : (∏ i, (n i:ℝ)) = ∏ i ∈ S, ((2*⌊r i + 1⌋₊+1:ℕ):ℝ) := by
      simp only [n,apply_ite Nat.cast, Nat.cast_one,prod_ite_mem,univ_inter]
    rw [he]
    refine prod_le_prod (fun _ _ => by positivity) fun i hi => ?_
    push_cast
    linarith [Nat.floor_le (show 0 ≤ r i + 1 by linarith [hr i hi])]
  · intro z he hz
    apply in_box
    intro i
    by_cases hi : i ∈ S
    · simp only [lo,n,if_pos hi]
      have h : (z i).natAbs ≤ ⌊r i + 1⌋₊ := Nat.le_floor (by simpa using hz i hi)
      omega
    · simp [lo,n,hi,he _ hi]

lemma floor_cap (x : ℝ) : |(⌊x⌋:ℝ)| ≤ |x| + 1 := by
  rw [abs_le]
  constructor <;> linarith [Int.floor_le x,Int.lt_floor_add_one x,le_abs_self x,neg_le_abs x]

variable (μ : Law Ω) (k : Ω → K) (f : Ω → I → ℤ) (S : Finset I)

theorem price (r : Ω → I → ℝ) (hr : ∀ x i, i ∈ S → 0 ≤ r x i)
    (he : ∀ x y, k y = k x → ∀ i ∉ S, f y i = f x i)
    (hb : ∀ x y, k y = k x → ∀ i ∈ S, |(f y i:ℝ)| ≤ r x i + 1) :
    CE μ k f ≤ mean μ (fun x => ∑ i ∈ S, Real.log (2*r x i+3)) := by
  have hp x i (hi : i ∈ S) : 0 < 2*r x i + 3 := by linarith [hr x i hi]
  have hs x : Real.log (∏ i ∈ S, (2*r x i+3)) =
      ∑ i ∈ S, Real.log (2*r x i+3) := Real.log_prod fun i hi => (hp x i hi).ne'
  simp_rw [←hs]
  refine CE_support _ _ _ (A := fun x => ∏ i ∈ S, (2*r x i+3))
    (fun x _ => prod_pos (hp x)) fun x _ => ?_
  obtain ⟨B,hB,h⟩ := box_count (x:=f x) (hr x)
  exact ⟨B,hB,fun y _ e => h (f y) (he x y e) (hb x y e)⟩

variable (s X : Ω → I → ℝ)

theorem coordinate_cap {T : Finset I}
    (hs : ∀ x i, 0 < |s x i|) (hu : ∀ x i, |s x i| ≤ 1)
    {R : ℝ} (hR : 0 ≤ R) (hX : ∀ x i, |X x i| ≤ R) :
    signal μ s (trim T X) ≤ signal μ s (trim S X) +
      mean μ (fun x => ∑ i ∈ T \ S, (Real.log (2*R+3) - Real.log |s x i|)) := by
  let g (A : Finset I) (x : Ω) := grid (s x) (trim A X x)
  let kx := finer s (g S)
  let r (x : Ω) i := R / |s x i|
  refine CE_upper' μ (g T) s (g S) ?_
  refine (price μ kx (g T) (T \ S) r (fun x i _ => div_nonneg hR (hs x i).le) ?_ ?_).trans ?_
  · intro x y e i hi
    simp only [g,trim,←keep_grid]
    by_cases ht : i ∈ T
    · have hi' : i ∈ S := by_contradiction fun hh => hi (mem_sdiff.mpr ⟨ht,hh⟩)
      have he := congrFun (Prod.mk.inj e).2 i
      simpa [g,trim,←keep_grid,hi',ht] using he
    · simp [ht]
  · intro x y e i hi
    have et := (mem_sdiff.mp hi).1
    have es := (Prod.mk.inj e).1
    simp only [g,grid,trim,tag,Pi.div_apply,keep_yes T (X y) et,es,r]
    refine (floor_cap _).trans ?_
    rw [abs_div]
    exact add_le_add_left (div_le_div_of_nonneg_right (hX y i) (hs x i).le) _
  · refine mean_mono μ fun x => sum_le_sum fun i _ => ?_
    rw [←Real.log_div (by positivity) (hs x i).ne']
    refine Real.log_le_log (by unfold r; positivity) ?_
    unfold r
    rw [←mul_div_assoc,le_div_iff₀ (hs x i),add_mul,div_mul_cancel₀ _ (hs x i).ne']
    linarith [hu x i]

end DiagonalDimension
