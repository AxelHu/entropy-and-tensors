import PricedCover.Deadline

/-! Concrete finite staircases with any prescribed vector of step widths
and lengths. Extra vertices have zero duration. -/
namespace PricedCover
open Finset Function LocalDecoder
noncomputable section
variable {p m : ℕ} {I V : Type}

variable {N : ℕ} {n w : I → ℕ}

def stairs (N : ℕ) (n w : I → ℕ) (i : I) (v : Fin N) :=
  if v.val < n i then w i else 0

lemma respects : Respect (stairs N n w) w := by
  intro i v
  unfold stairs;split <;> simp

lemma steps_weight {k : ℕ} (hk : k ≤ N) (b : ℕ) :
    (∑ v : Fin N, if v.val < k then b else 0) = k * b := by
  rw [Fin.sum_univ_eq_sum_range (f:=fun v => if v < k then b else 0)]
  have e : (range N).filter (fun v => v < k) = range k := by
    ext v
    simp only [mem_filter,mem_range]
    omega
  rw [←sum_filter,e,sum_const,card_range,nsmul_eq_mul,Nat.cast_id]

lemma steps_total (hn : ∀ i, n i ≤ N) (i : I) :
    ∑ v, stairs N n w i v = n i * w i := steps_weight (hn i) (w i)

lemma steps_sq (hn : ∀ i, n i ≤ N) (i : I) :
    (∑ v, (stairs N n w i v)^2) = n i * (w i)^2 := by
  rw [←steps_weight (hn i) ((w i)^2)]
  apply sum_congr rfl
  intro v _
  unfold stairs;split <;> simp

variable [Fintype I]

lemma stair_cost (hn : ∀ i, n i ≤ N) (hw : ∀ i, 0 < w i) (i : I) :
    2 * (∑ v, height (stairs N n w) i v) = w i * (n i * (n i + 1)) := by
  have h := height_cost (stairs N n w) i
  have e : score (stairs N n w i) (height (stairs N n w) i) =
      w i * (∑ v, height (stairs N n w) i v) := by
    rw [mul_sum]
    apply sum_congr rfl
    intro v _
    rcases respects (N:=N) (n:=n) (w:=w) i v with e|e
    · simp [e,height,finish]
    · rw [e]
  rw [e,target,steps_total hn,steps_sq hn] at h
  apply Nat.eq_of_mul_eq_mul_left (hw i)
  rw [mul_left_comm,h]
  ring

lemma stair_exponent (hn : ∀ i, n i ≤ N) :
    cost (stairs N n w) = ∑ i, n i * w i := by
  unfold cost
  simp_rw [steps_total hn]

def stairTarget (n w : I → ℕ) :=
  (∑ i, n i * w i)^2 + ∑ i, n i * (w i)^2

lemma stair_target (hn : ∀ i, n i ≤ N) :
    target (flat (stairs N n w)) = stairTarget n w := by
  unfold target stairTarget
  rw [Fintype.sum_prod_type,Fintype.sum_prod_type]
  simp only [flat,steps_total hn,steps_sq hn]

lemma reserves_of_cost {a : I → V → ℕ} [Fintype V]
    (small : cost a < Fintype.card V) : Reserves a := by
  intro i
  by_contra! h
  have e : (∑ v : V, 1) ≤ ∑ v, a i v :=
    sum_le_sum fun v _ => Nat.one_le_iff_ne_zero.mpr (h v)
  have u := single_le_sum (f:=fun j => ∑ v, a j v)
    (fun _ _ => Nat.zero_le _) (mem_univ i)
  exact not_le.mpr small (by simpa [cost] using e.trans u)

lemma steps_lower {M : ℕ} {F : Family I}
    (hn : ∀ i, n i ≤ N) (hw : ∀ i, 0 < w i)
    (maximal : ∀ s ∈ F, ∑ i ∈ s, w i ≤ M)
    (big : stairTarget n w ≤ 2*M*N)
    {a : I → Fin N → ℕ} (h : Covers F (demand (stairs N n w)) a) :
    stairTarget n w ≤ 2 * M * cost a := by
  classical
  by_cases z : cost a < N
  · let P := ∏ i, w i
    let r := fun i => ∏ j ∈ univ.erase i, w j
    have hp : 0 < P := prod_pos (fun i _ => hw i)
    have hr : ∀ i, w i * r i = P := fun i => mul_prod_erase _ _ (mem_univ i)
    rw [←stair_target (w:=w) hn]
    exact deadline _ _ w r hp hr maximal respects
      (reserves_of_cost (by simpa using z)) h
  exact big.trans (Nat.mul_le_mul_left _ (le_of_not_gt z))

end
end PricedCover
