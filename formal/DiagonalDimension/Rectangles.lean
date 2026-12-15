import DiagonalDimension.Box

/-! Cover key fibers by coordinate boxes with separate inflation factors. -/
noncomputable section
namespace DiagonalDimension
open Finset
open scoped Classical
open PadicOverlap PadicOverlap.Law
open DiagonalOverlap

variable {I A X Y : Type*} [Fintype I] [DecidableEq X] [DecidableEq Y]

lemma fiber_cost (U : Finset A) (f : A → X) (g : A → Y) {C : ℝ}
    (h : ∀ x ∈ U, ∃ t : Finset Y, (t.card:ℝ) ≤ C ∧ ∀ y ∈ U, f y = f x → g y ∈ t) :
    ((U.image g).card:ℝ) ≤ (U.image f).card * C := by
  let B (z : X) := (U.filter fun y => f y = z).image g
  have hs : U.image g ⊆ (U.image f).biUnion B := by
    intro v hv
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hv
    exact mem_biUnion.mpr ⟨_,mem_image_of_mem f hx,mem_image_of_mem g (mem_filter.mpr ⟨hx,rfl⟩)⟩
  refine (Nat.cast_le.mpr ((card_le_card hs).trans card_biUnion_le)).trans ?_
  rw [Nat.cast_sum,←nsmul_eq_mul,←sum_const]
  refine sum_le_sum fun z hz => ?_
  obtain ⟨x,hx,rfl⟩ := mem_image.mp hz
  obtain ⟨t,ht,he⟩ := h x hx
  refine le_trans (Nat.cast_le.mpr (card_le_card ?_)) ht
  intro v hv
  obtain ⟨y,hy,rfl⟩ := mem_image.mp hv
  exact he y (mem_filter.mp hy).1 (mem_filter.mp hy).2

def rectFee (I : Type*) [Fintype I] (R : ℕ) : ℝ := (4*(R:ℝ)+3)^Fintype.card I

lemma rect_cost (R : ℕ) (q : I → ℝ) (hq : ∀ i, 0 ≤ q i) (z : I → ℝ) :
    ∃ t : Finset (I → ℤ), (t.card:ℝ) ≤ rectFee I R * Real.exp (∑ i, q i) ∧
      ∀ y : I → ℝ, (∀ i, |y i - z i| ≤ 2*R*Real.exp (q i)) → tag y ∈ t := by
  let k (i : I) := ⌈2*(R:ℝ)*Real.exp (q i)⌉₊
  let u (i : I) := 2*k i + 1
  refine ⟨box (fun i => tag z i - k i) u, (box_card _ _).trans ?_, ?_⟩
  · rw [rectFee,Real.exp_sum,←card_univ,←prod_const,←prod_mul_distrib]
    refine prod_le_prod (by intros; positivity) fun i _ => ?_
    simp only [u,Nat.cast_add,Nat.cast_mul,Nat.cast_one,Nat.cast_ofNat]
    have hk : (k i:ℝ) < 2*R*Real.exp (q i) + 1 := Nat.ceil_lt_add_one (by positivity)
    linarith only [hk,Real.one_le_exp_iff.mpr (hq i)]
  · intro y hy
    apply in_box
    intro i
    have hh : |y i - z i| ≤ k i := (hy i).trans (Nat.le_ceil _)
    have ha := floor_near (abs_le.mp hh).2
    have hb := floor_near (x:=z i) (y:=y i) (n:=k i) (by linarith [(abs_le.mp hh).1])
    unfold tag u
    omega

end DiagonalDimension
