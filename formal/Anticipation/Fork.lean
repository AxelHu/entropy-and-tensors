import Anticipation.Measure

/-! A sparse exceptional family and a plentiful family below the same thin tube. -/
open Finset
namespace Anticipation
set_option maxHeartbeats 1200000

open Metric MeasureTheory
variable {μ : Measure ℝ} [IsFiniteMeasure μ]


theorem sum_children {S : Finset Stream} {a b : ℕ} {x : Stream}
    (hb : a ≤ b) (h : Apart S b) (hs : ∀ y ∈ S, Same y x a) :
    ∑ y ∈ S, mass μ y b ≤ mass μ x a := by
  let f := fun y : Stream => tube y b
  have hd : (↑S : Set Stream).PairwiseDisjoint f := by
    intro y hy z hz hne
    exact tube_disjoint (fun g => hne (h y hy z hz g))
  have hm : ∀ y ∈ S, MeasurableSet (f y) := fun y _ =>
    (compact_K.isClosed.inter isClosed_closedBall).measurableSet
  have hg : (⋃ y ∈ S, f y) ⊆ tube x a :=
    Set.iUnion₂_subset (fun y hy => tube_sub (hs y hy) hb)
  have g := measureReal_mono (μ := μ) hg
  rw [measureReal_biUnion_finset hd hm] at g
  exact g

theorem departure {e : ℕ} {x z : Stream} (h : Same z x (start e)) (hz : stays e z) :
    ∃ S : Finset Stream, S.card ≤ 2 ^ (span (width e) - width e) ∧
      (∀ y ∈ S, Same y x (start e)) ∧ mass μ x (start e) ≤
      mass μ z (core e) + ∑ y ∈ S, mass μ y (start (e+1)) := by
  obtain ⟨S,hc,hs,hg⟩ := leave_cover e x
  refine ⟨S,hc,hs,?_⟩
  let f := fun y : Stream => tube y (start (e+1))
  have hi : tube x (start e) ⊆ tube z (core e) ∪ ⋃ y ∈ S, f y := by
    intro t ht
    obtain ⟨v,rfl,hv⟩ := in_tube ht
    by_cases hp : stays e v
    · exact Or.inl (member.mpr (echo (hv.trans h.symm) hp hz))
    obtain ⟨y,hy,hu⟩ := hg v hv hp
    exact Or.inr (Set.mem_iUnion₂.mpr ⟨y,hy,member.mpr hu⟩)
  exact (measureReal_mono (μ := μ) hi).trans ((measureReal_union_le _ _).trans
    (add_le_add le_rfl (measureReal_biUnion_finset_le S f)))

def Narrow (μ : Measure ℝ) (k : ℕ) : Prop :=
  ∀ x a, 8 * mass μ x (a+k) ≤ mass μ x a

def dense (k : ℕ) := span k - k + 1

theorem heavy {e k : ℕ} (h : width e = k) (g : Narrow μ k)
    (x : Stream) (hx : 0 < mass μ x (start e)) :
    ∃ y, Same y x (start e) ∧
      mass μ x (start e) ≤ (2:ℝ)^(dense k) * mass μ y (start (e+1)) := by
  subst k
  obtain ⟨P,hP,ht,_⟩ := stay_pack e x
  obtain ⟨z,hz⟩ := card_pos.mp (hP.symm ▸ (by positivity : 0 < 2 ^ (span (width e)-1)))
  obtain ⟨hs,hu⟩ := ht z hz
  have h₀ := g z (start e)
  rw [mass_eq hs] at h₀
  change 8 * mass μ z (core e) ≤ _ at h₀
  obtain ⟨S,hc,hv,hsum⟩ := departure (μ := μ) hs hu
  by_contra! p
  have hi : (2:ℝ)^dense (width e) *
      ∑ y ∈ S, mass μ y (start (e+1)) ≤ S.card * mass μ x (start e) := by
    rw [mul_sum,← nsmul_eq_mul,← sum_const]
    exact sum_le_sum (fun y hy => (p y (hv y hy)).le)
  have ha : (S.card:ℝ) ≤ (2:ℝ)^(span (width e)-width e) := by exact_mod_cast hc
  have he := hi.trans (mul_le_mul_of_nonneg_right ha hx.le)
  rw [dense,pow_succ,mul_assoc] at he
  have he' := le_of_mul_le_mul_left he (by positivity)
  linarith

theorem light {e k : ℕ} (h : width e = k) (g : Narrow μ k)
    (x : Stream) :
    ∃ y, Same y x (start e) ∧
      (2:ℝ)^(span k + 1) * mass μ y (start (e+1)) ≤ mass μ x (start e) := by
  subst k
  obtain ⟨P,hP,ht,hd⟩ := stay_pack e x
  have hpp : 0 < P.card := by rw [hP]; positivity
  obtain ⟨z,hz⟩ := card_pos.mp hpp
  obtain ⟨hs,hu⟩ := ht z hz
  have h₀ := g z (start e)
  rw [mass_eq hs] at h₀
  change 8 * mass μ z (core e) ≤ _ at h₀
  have hsum := sum_children (μ := μ) (core_lt e).le hd (x := z) (fun y hy =>
    echo ((ht y hy).1.trans hs.symm) (ht y hy).2 hu)
  by_contra! p
  have hi : P.card * mass μ x (start e) < (2:ℝ)^(span (width e)+1) *
      ∑ y ∈ P, mass μ y (start (e+1)) := by
    rw [mul_sum,← nsmul_eq_mul,← sum_const]
    exact sum_lt_sum_of_nonempty (card_pos.mp hpp) (fun y hy => p y (ht y hy).1)
  have hl : 1 ≤ span (width e) := (pos e).trans_le (Nat.le_add_right _ _)
  have eq : (2:ℝ)^(span (width e)+1) = P.card * 4 := by
    rw [hP,show span (width e) + 1 = span (width e) - 1 + 2 by omega,pow_add]
    push_cast
    norm_num
  rw [eq,mul_assoc] at hi
  have he := lt_of_mul_lt_mul_left hi (by positivity)
  linarith [mass_nonneg μ z (core e)]

end Anticipation
