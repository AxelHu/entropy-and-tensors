import PricedCover.Schedule

/-! A finite dual certificate for any family of allowed teams.
Job durations encode a fractional packing of slots. -/
namespace PricedCover
open Finset Function LocalDecoder
noncomputable section
variable {p m : ℕ} {I V : Type}

variable [Fintype I] [Fintype V]

def flat (d : I → V → ℕ) (j : I × V) := d j.1 j.2

def priority (i : I) (v : V) : ℕ := level (i,v)

def height (d : I → V → ℕ) (i : I) (v : V) :=
  finish (d i) (priority i) v

def demand (d : I → V → ℕ) (e : I → V) := ∑ i, height d i (e i)

def Reserves (a : I → V → ℕ) : Prop := ∀ i, ∃ v, a i v = 0

def Respect (d : I → V → ℕ) (w : I → ℕ) : Prop := ∀ i v, d i v = 0 ∨ d i v = w i

lemma demand_bound (d : I → V → ℕ) (e : I → V) :
    demand d e ≤ cost d := by
  apply sum_le_sum
  intro i _
  apply (workload_below _ _ _).trans
  apply sum_le_sum
  intro v _
  split <;> omega

lemma height_cost (d : I → V → ℕ) (i : I) :
    2 * score (d i) (height d i) = target (d i) :=
  target_eq _ (fun _ _ e => (Prod.mk.inj (level_inj e)).2)

lemma one_scale (d a : I → V → ℕ) (F : Family I)
    (w r : I → ℕ) {P M : ℕ} (recip : ∀ i, w i * r i = P)
    (maximal : ∀ s ∈ F, ∑ i ∈ s, w i ≤ M)
    (z : Reserves a) (h : Covers F (demand d) a) (q : ℕ) :
    P * workload (flat d) (flat fun i v => a i v * r i) q ≤ M * q := by
  have take (i : I) : ∃ v, a i v * r i ≤ q ∧
      workload (d i) (fun v => a i v * r i) q ≤ height d i v := by
    apply workload_attained (d i) _ (priority i) q
    obtain ⟨v,hv⟩ := z i
    exact ⟨v,by simp [hv]⟩
  choose e he hh using take
  apply le_trans (b:=P * demand d e)
  · apply Nat.mul_le_mul_left
    unfold workload
    rw [Fintype.sum_prod_type]
    exact sum_le_sum (fun i _ => hh i)
  apply le_trans (Nat.mul_le_mul_left P (h e))
  by_cases nf : F.Nonempty
  · obtain ⟨s,hs,eq⟩ := exists_mem_eq_sup F nf (fun s => ∑ i ∈ s, a i (e i))
    unfold gain
    rw [eq]
    apply le_trans _ (Nat.mul_le_mul_right q (maximal s hs))
    rw [mul_sum,sum_mul]
    apply sum_le_sum
    intro i _
    rw [←recip i,mul_assoc,mul_comm (r i)]
    exact Nat.mul_le_mul_left _ (he i)
  simp [gain,not_nonempty_iff_eq_empty.mp nf]

theorem deadline (d a : I → V → ℕ) {F : Family I}
    (w r : I → ℕ) {P M : ℕ} (hp : 0 < P) (recip : ∀ i, w i * r i = P)
    (maximal : ∀ s ∈ F, ∑ i ∈ s, w i ≤ M) (hw : Respect d w)
    (z : Reserves a) (h : Covers F (demand d) a) :
    target (flat d) ≤ 2 * M * cost a := by
  let key := flat fun i v => a i v * r i
  apply (target_le _ key).trans
  rw [mul_assoc]
  apply Nat.mul_le_mul_left
  change score _ _ ≤ M * ∑ i, ∑ v, a i v
  unfold score
  rw [Fintype.sum_prod_type,mul_sum]
  apply sum_le_sum
  intro i _
  rw [mul_sum]
  apply sum_le_sum
  intro v _
  by_cases hv : d i v = 0
  · simp [flat,hv]
  apply Nat.le_of_mul_le_mul_left _ hp
  have e := one_scale d a F w r recip maximal z h (key (i,v))
  rw [workload_hits _ _ _ (show flat d (i,v) ≠ 0 from hv)]
  change P * (d i v * _) ≤ _
  rw [(hw i v).resolve_left hv,mul_left_comm]
  apply le_trans (Nat.mul_le_mul_left _ e)
  change w i * (M * (a i v * r i)) ≤ P * (M * a i v)
  rw [←recip i]
  exact le_of_eq (by ac_rfl)

end
end PricedCover
