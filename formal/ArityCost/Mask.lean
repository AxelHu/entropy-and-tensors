import LocalDecoder.Arithmetic

/-! An integer sieve on words. Marking a letter consumes at most one
factor in the product divisibility estimate. -/
namespace ArityCost
open Finset Function LocalDecoder
noncomputable section
variable {p a b t L m n M : ℕ} {ι σ : Type} [Fintype ι] [Fintype σ] [DecidableEq ι]

def count (j : ι) (w : σ → ι) : ℤ := ∑ s, if w s = j then 1 else 0

def mask (I : Finset ι) (w : σ → ι) : ℤ := ∏ j ∈ I, (1 - count j w)

variable [DecidableEq σ]

def value (I : Finset ι) (q : σ → ι → ℤ) : ℤ :=
  ∑ w : σ → ι, mask I w * ∏ s, q s (w s)

variable {I : Finset ι} {j : ι} (q : σ → ι → ℤ)

lemma value_empty : value ∅ q = ∏ s, ∑ j, q s j := by
  classical
  rw [Fintype.prod_sum]
  simp [value,mask]

def mark (j : ι) (s : σ) : σ → ι → ℤ :=
  fun r i => (if r = s then if i = j then 1 else 0 else 1) * q r i

omit [Fintype ι] in
lemma mark_prod (s : σ) (w : σ → ι) :
    ∏ r, mark q j s r (w r) = (if w s = j then 1 else 0) * ∏ r, q r (w r) := by
  unfold mark
  rw [prod_mul_distrib]
  congr 1
  simp

lemma value_step (h : j ∉ I) :
    value (insert j I) q = value I q - ∑ s, value I (mark q j s) := by
  unfold value
  rw [sum_comm (s:=univ) (t:=univ) (f:=fun (s : σ) (w : σ → ι) =>
    mask I w * ∏ r, mark q j s r (w r)),←sum_sub_distrib]
  apply sum_congr rfl
  intro w _
  simp only [mark_prod,mask,prod_insert h,count]
  simp only [←Finset.mul_sum,←Finset.sum_mul]
  ring

omit [DecidableEq ι] in
lemma product_many (S : Finset σ) (f : σ → ℤ) (h : ∀ s ∈ S, dv p b (f s)) :
    dv p (S.card*b) (∏ s, f s) := by
  have g : dv p (S.card*b) (∏ s ∈ S, f s) := by
    unfold dv
    rw [mul_comm,pow_mul,←prod_const]
    exact prod_dvd_prod_of_dvd _ _ h
  rw [←Finset.prod_mul_prod_compl S f]
  exact dvd_mul_of_dvd_left g _

lemma divisible (I : Finset ι) (S : Finset σ) (r : ℕ)
    (h : ∀ s ∈ S, dv p b (∑ j, q s j)) (l : I.card + r ≤ S.card) :
    dv p (r*b) (value I q) := by
  induction I using Finset.induction_on generalizing S q with
  | empty =>
    rw [value_empty]
    exact (product_many S _ h).weaken (Nat.mul_le_mul_right _ (by simpa using l))
  | @insert j I hj ih =>
    rw [value_step q hj]
    rw [card_insert_of_notMem hj] at l
    refine (ih q S h (by omega)).sub (Finset.dvd_sum fun s _ => ih _ (S.erase s) ?_ ?_)
    · intro i hi
      obtain ⟨ne,mem⟩ := mem_erase.mp hi
      simpa [mark,ne] using h i mem
    by_cases hs : s ∈ S
    · rw [card_erase_of_mem hs];omega
    simpa [hs] using (show I.card + r ≤ S.card by omega)

end
end ArityCost
