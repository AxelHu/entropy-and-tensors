import CriticalSlices.Crowd

/-! One step of the tube-counting argument. -/
noncomputable section
namespace FixedSlices
open SimilarityDimension Module Filter Topology Finset MeasureTheory Metric
open scoped Classical RealInnerProductSpace
universe v u
variable {B : Type u} {E : Type v} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E]

variable {R C M m : ℝ} {T L S : Submodule ℝ E} {f : B → E}

omit [FiniteDimensional ℝ E] [InnerProductSpace ℝ E] in
lemma pair_bound {a b : Finset B} (P : B → B → Prop)
    (h₁ : ∀ x ∈ a, m ≤ ((b.filter (P x)).card:ℝ))
    (h₂ : ∀ y ∈ b, ((a.filter fun x => P x y).card:ℝ) ≤ C) :
    (a.card:ℝ)*m ≤ b.card*C := by
  calc
    _ = ∑ _x ∈ a, m := by rw [sum_const,nsmul_eq_mul]
    _ ≤ ∑ x ∈ a, ∑ y ∈ b, if P x y then (1:ℝ) else 0 := by
      exact sum_le_sum fun x hx => (h₁ x hx).trans_eq (sum_boole _ _).symm
    _ ≤ _ := by
      rw [sum_comm]
      apply (sum_le_sum (g:=fun _ => C) (fun y hy => ?_)).trans_eq
      · rw [sum_const,nsmul_eq_mul]
      · rw [sum_boole]
        exact h₂ _ hy

def tube (f : B → E) (V : Submodule ℝ E) (r : ℝ) (s : Finset B) (x : B) : Finset B :=
  s.filter fun y => ‖shadow V (f y-f x)‖ ≤ r

def Narrow (f : B → E) (V : Submodule ℝ E) (r M : ℝ) (s : Finset B) :=
  ∀ t ⊆ s, (∀ y ∈ t, ∀ x ∈ t, ‖shadow V (f y-f x)‖ ≤ r) → (t.card:ℝ) ≤ M

lemma thin_zone (f : B → E) (V : Submodule ℝ E) (r M : ℝ) (hM : 0 ≤ M)
    (s : Finset B) :
    Narrow f V r M (s.filter fun x => ((tube f V r s x).card:ℝ) ≤ M) := by
  intro t ht hp
  rcases t.eq_empty_or_nonempty with he | ⟨x,hx⟩
  · simpa [he] using hM
  apply le_trans _ (mem_filter.mp (ht hx)).2
  refine Nat.cast_le.mpr (card_le_card fun y hy => ?_)
  exact mem_filter.mpr ⟨(mem_filter.mp (ht hy)).1,hp y hy x hx⟩

lemma intersect_tubes (h : Crowd.{v,u} E R C) (hC : 0 ≤ C)
    (hs : ∀ x y, x ≠ y → 1 < ‖f x - f y‖)
    {r t : ℝ} (ha : ∀ x, ‖shadow L x‖ ≤ 2*r → ‖shadow T x‖ ≤ 2*t → ‖x‖ ≤ R)
    (a : Finset B) (x z : B) (hb : ∀ y ∈ a, ‖shadow L (f y-f x)‖ ≤ r) :
    ((a.filter fun y => ‖shadow T (f z-f y)‖ ≤ t).card:ℝ) ≤ C := by
  let b := a.filter fun y => ‖shadow T (f z-f y)‖ ≤ t
  rcases b.eq_empty_or_nonempty with h₀ | ⟨w,hw⟩
  · change (b.card:ℝ) ≤ _
    simpa [h₀] using hC
  apply le_trans _ (mul_one C).le
  refine h f b (f w) 1 (by norm_num) ?_ ?_
  · intro y hy
    refine ha _ ?_ ?_
    · rw [show f y - f w = (f y-f x) - (f w-f x) by abel,map_sub]
      exact (norm_sub_le _ _).trans ((add_le_add
        (hb y (mem_filter.mp hy).1) (hb w (mem_filter.mp hw).1)).trans_eq (two_mul r).symm)
    rw [show f y - f w = (f z-f w) - (f z-f y) by abel,map_sub]
    exact (norm_sub_le _ _).trans ((add_le_add
      (mem_filter.mp hw).2 (mem_filter.mp hy).2).trans_eq (two_mul t).symm)
  · intro u _ he
    have hu : u.card ≤ 1 := card_le_one.mpr fun y hy z hz =>
      Classical.byContradiction fun hn => (hs y z hn).not_ge (he y hy z hz)
    exact_mod_cast hu

end FixedSlices
