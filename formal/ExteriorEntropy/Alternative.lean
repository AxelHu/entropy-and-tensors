import ExteriorEntropy.Medium

noncomputable section
namespace ExteriorEntropy
open Finset Function Module ExteriorSieve FactorialThreshold NullWindow
open scoped Classical

variable {K V W : Type} [Field K] [AddCommGroup V] [Module K V]
  [AddCommGroup W] [Module K W] {k h r a d n : ℕ}

variable {s t l : Finset (Submodule K V)} {A S T H U : Submodule K V}
variable [FiniteDimensional K V] [Finite K] {X Y : Finset (Dual K V)}
    {b m : ℕ}

def batchPrice (s : Finset (Submodule K V)) (r k a d : ℕ) : Prop :=
  r+d ≤ width s ∧
  (width s - d) * r.choose (k+2) + r*(d*(a*(r-1).choose (k+1))) ≤
    r * volume s (k+2)

lemma batch_price (hr : uniform s r) (hrb : r ≤ b)
    (hX : largeLinks X s k (a*(r-1).choose (k+1)) b)
    (hc : (width s+d)*Nat.card K ^ (b+d) < X.card) :
    batchPrice s r k a d := by
  have hx : X ⊆ points (common s) := by
    intro x hx
    obtain ⟨hne,t,ht,⟨H,hH⟩,_,hp,_⟩ := hX x hx
    exact (mem_points ..).mpr ⟨hne,(common_le (ht hH)).trans (hp H hH)⟩
  have hu := card_le_card hx
  rw [card_points] at hu
  have hw : 0 < width s := by
    by_contra! h
    rw [show cod (common s) = 0 from Nat.eq_zero_of_le_zero h,pow_zero] at hu
    omega
  refine ⟨?_,batch hr hrb hX hc⟩
  have h : Nat.card K^(r+d) ≤ Nat.card K^width s := calc
    _ ≤ Nat.card K^(b+d) := Nat.pow_le_pow_right Nat.card_pos (by omega)
    _ ≤ (width s+d)*Nat.card K^(b+d) := Nat.le_mul_of_pos_left _ (by omega)
    _ ≤ _ := hc.le.trans (hu.trans (Nat.sub_le ..))
  exact (Nat.pow_le_pow_iff_right (two_field K)).mp h

omit [FiniteDimensional K V] [Finite K] in
lemma mass_small (hc : X.card ≤ n) (hs : ∀ x ∈ X, (through s x).card ≤ a) :
    mass s X ≤ n*a := by
  apply (sum_le_sum hs).trans
  simpa using Nat.mul_le_mul_right a hc

lemma pivot_or_bound (hs : uniform s r) (hu : ∀ x ∈ X, usable s x)
    (hn : ¬hasPivot s r k m) : ∀ x ∈ X, (through s x).card ≤ m := by
  intro x hx
  exact le_of_not_gt fun ht => hn (high hs (hu x hx) ht.le k)

/-- Single cutoff, used while the logarithmic density is bounded. -/
theorem pivot_or_batch (hs : uniform s r) (hr : 1 < r) (hq : 8 ≤ Nat.card K^r)
    (hn : 2*(4*(width s+2))^r ≤ s.card)
    (h : 16*((width s+d)*Nat.card K^(r+d)*m) < s.card*Nat.card K^r) :
    hasPivot s r k m ∨ batchPrice s r k 1 d := by
  obtain ⟨X,hx,hm⟩ := available hs hq hn
  by_cases hp : hasPivot s r k m
  · exact Or.inl hp
  have hc : (width s+d)*Nat.card K^(r+d) < X.card := by
    by_contra! ht
    exact h.not_ge (hm.trans (Nat.mul_le_mul_left _ (mass_small ht (pivot_or_bound hs hx hp))))
  right
  exact batch_price hs le_rfl (by simpa using one_site hs hr hx k) hc

omit [FiniteDimensional K V] [Finite K] in
lemma mass_cut (s : Finset (Submodule K V)) (X : Finset (Dual K V)) (p : Dual K V → Prop) [DecidablePred p] :
    mass s (X.filter p) + mass s (X.filter fun x => ¬ p x) = mass s X :=
  sum_filter_add_sum_filter_not ..

end ExteriorEntropy
end
