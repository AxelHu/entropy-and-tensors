import AffineEmbeddings.WordCount

/-! Eliminate a rational dependence while retaining nonnegative coefficients. -/

noncomputable section
namespace AffineEmbeddings
open Finset
open scoped Classical
namespace RationalCone
variable {A : Type*} {I : Finset A} {β : A → ℝ} {a b x : ℝ} {y z : A → ℚ}

def value (β : A → ℝ) (I : Finset A) (w : A → ℚ) : ℝ :=
  ∑ i ∈ I, (w i : ℝ)*β i

def expresses (β : A → ℝ) (I : Finset A) (x : ℝ) : Prop :=
  ∃ w : A → ℚ, (∀ i ∈ I, 0 ≤ w i) ∧ value β I w = x

def unbounded (β : A → ℝ) (I : Finset A) (a b : ℝ) : Prop :=
  ∀ N : ℕ, ∃ n : ℕ, N ≤ n ∧ expresses β I (n*a+b)

lemma subtract (β : A → ℝ) (I : Finset A) (y z : A → ℚ) (k : ℚ) :
    value β I (fun i => y i - k*z i) = value β I y - k*value β I z := by
  simp only [value,Rat.cast_sub,Rat.cast_mul,sub_mul,mul_sum,sum_sub_distrib,mul_assoc]

lemma erase_step (hx : expresses β I x)
    (hz : value β I z = 0) (hp : ∃ i ∈ I, 0 < z i) :
    ∃ i ∈ I, expresses β (I.erase i) x := by
  obtain ⟨w,hw,hx⟩ := hx
  let J := I.filter fun i => 0 < z i
  have hne : J.Nonempty := by
    obtain ⟨i,hi,hz'⟩ := hp
    exact ⟨i,mem_filter.mpr ⟨hi,hz'⟩⟩
  obtain ⟨j,hj,hm⟩ := exists_min_image J (fun i => w i / z i) hne
  obtain ⟨hi,hpos⟩ := mem_filter.mp hj
  let k := w j / z j
  have hk : 0 ≤ k := div_nonneg (hw _ hi) hpos.le
  refine ⟨j,hi,fun i => w i-k*z i,?_,?_⟩
  · intro i hi'
    have ht := mem_of_mem_erase hi'
    by_cases hc : 0 < z i
    · exact sub_nonneg.mpr ((le_div_iff₀ hc).mp (hm i (mem_filter.mpr ⟨ht,hc⟩)))
    exact sub_nonneg.mpr ((mul_nonpos_of_nonneg_of_nonpos hk (not_lt.mp hc)).trans (hw _ ht))
  have he : w j - k*z j = 0 := sub_eq_zero.mpr (div_mul_cancel₀ _ hpos.ne').symm
  unfold value
  rw [sum_erase_eq_sub hi]
  simp only [he,Rat.cast_zero,zero_mul,sub_zero]
  exact (subtract β I w z k).trans (by rw [hz,mul_zero,sub_zero,hx])

lemma unbounded.erase (h : unbounded β I a b) (hz : value β I z = 0)
    (hp : ∃ i ∈ I, 0 < z i) : ∃ i ∈ I, unbounded β (I.erase i) a b := by
  by_contra hn
  unfold unbounded at hn
  push Not at hn
  choose! N hN using hn
  obtain ⟨n,hn',he⟩ := h (I.sup N)
  obtain ⟨i,hi,hx⟩ := erase_step he hz hp
  exact hN i hi n ((le_sup hi).trans hn') hx

lemma expresses.extend {i : A} (h : expresses β (I.erase i) a) : expresses β I a := by
  obtain ⟨w,hw,he⟩ := h
  by_cases hi : i ∈ I
  · let c : A → ℚ := fun j => if j = i then 0 else w j
    refine ⟨c,?_,?_⟩
    · intro j hj
      by_cases heq : j = i
      · simp [c,heq]
      simpa [c,heq] using hw j (mem_erase.mpr ⟨heq,hj⟩)
    rw [value,← add_sum_erase I _ hi,show c i = 0 by simp [c],Rat.cast_zero,zero_mul,zero_add]
    exact (sum_congr rfl fun j hj => by rw [show c j = w j by simp [c,(mem_erase.mp hj).1]]).trans he
  rw [erase_eq_of_notMem hi] at hw he
  exact ⟨w,hw,he⟩

end RationalCone
end AffineEmbeddings
