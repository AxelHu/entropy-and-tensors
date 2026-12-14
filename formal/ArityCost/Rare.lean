import ArityCost.Mask

/-! The sieve erases every word containing a marked letter exactly
once. Conversely the sieve never affects the low residues when each
marked row is sufficiently deep. -/
namespace ArityCost
open Finset Function LocalDecoder
noncomputable section
variable {p a b t L m n M : ℕ} {ι σ : Type} [Fintype ι] [Fintype σ] [DecidableEq ι] [DecidableEq σ]

omit [Fintype ι] in
lemma repeated {I : Finset ι} {w : σ → ι} {s : σ}
    (h : mask I w ≠ 0) (g : w s ∈ I) : ∃ r ≠ s, w r = w s := by
  by_contra! a
  have e : count (w s) w = 1 := by
    unfold count
    rw [Finset.sum_eq_single_of_mem s (mem_univ _)]
    · simp
    intro r _ ne
    simp [a r ne]
  exact h (Finset.prod_eq_zero g (by rw [e,sub_self]))

omit [Fintype ι] [DecidableEq σ] in
lemma unmarked {I : Finset ι} {w : σ → ι} (h : ∀ s, w s ∉ I) :
    mask I w = 1 := by
  unfold mask
  refine prod_eq_one fun j hj => ?_
  have z (s : σ) : w s ≠ j := fun e => h s (e.symm ▸ hj)
  simp [count,z]

lemma agrees (I : Finset ι) (q : σ → ι → ℤ)
    (h : ∀ s, ∀ j ∈ I, dv p b (q s j)) :
    dv p b (value I q - ∏ s, ∑ j, q s j) := by
  rw [Fintype.prod_sum,value,←sum_sub_distrib]
  apply Finset.dvd_sum
  intro w _
  by_cases a : ∀ s, w s ∉ I
  · rw [unmarked a,one_mul,sub_self]; exact dv.zero _ _
  push Not at a
  obtain ⟨s,hs⟩ := a
  have g := Dvd.dvd.trans (h s _ hs) (dvd_prod_of_mem (fun r => q r (w r)) (mem_univ s))
  exact dvd_sub (dvd_mul_of_dvd_right g _) g

omit [Fintype ι] [DecidableEq ι] [Fintype σ] in
lemma low_product (hp : p.Prime) (f : σ → ℤ) (d : σ → ℕ)
    (h : ∀ i, ¬ dv p (d i + 1) (f i)) (s : Finset σ) :
    ¬ dv p ((∑ i ∈ s, d i) + 1) (∏ i ∈ s, f i) := by
  induction s using Finset.induction_on with
  | empty => simpa [dv] using (show ¬(p:ℤ) ∣ 1 from by exact_mod_cast hp.not_dvd_one)
  | @insert i S hi ih =>
    rw [sum_insert hi,prod_insert hi]
    exact nondvd_mul hp (h i) ih

lemma visible (hp : p.Prime) (I : Finset ι) (q : σ → ι → ℤ)
    (S : Finset σ) {c : ℕ} (hc : 0 < c) (hs : 0 < S.card)
    (h : ∀ s, ∀ j ∈ I, dv p (S.card*c) (q s j))
    (l : ∀ s ∈ S, ¬dv p c (∑ j, q s j))
    (u : ∀ s ∉ S, ¬dv p 1 (∑ j, q s j)) :
    ¬dv p (S.card*c) (value I q) := by
  let d := fun i => if i ∈ S then c-1 else 0
  have a : ∀ i, ¬dv p (d i+1) (∑ j, q i j) := by
    intro i
    by_cases hi : i ∈ S
    · simpa [d,hi,Nat.sub_add_cancel hc] using l _ hi
    simpa [d,hi] using u _ hi
  have e : ∑ i, d i = S.card*(c-1) := by simp [d]
  intro g
  apply low_product hp _ _ a univ
  have z := g.sub (agrees _ _ h)
  rw [sub_sub_cancel] at z
  apply z.weaken
  rw [e,Nat.mul_sub,Nat.mul_one]
  have := Nat.le_mul_of_pos_right S.card hc
  omega

end
end ArityCost
