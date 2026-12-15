import NilpotentSystems.Projection

/-! One axis of the weighted Newton expansion, with coefficients in any abelian group. -/
noncomputable section
namespace NilpotentSystems
open Set Filter Subgroup Group
open scoped BigOperators Classical commutatorElement

variable {J A : Type} [AddCommGroup A] {w : J → ℕ} {d : ℕ} {P : Input J → A}

lemma walk_repeat (P : Input J → A) (i : J) (k : ℕ) (s : List J) :
    walk (List.replicate k i ++ s) P = walk s ((fwdDiff (unit i))^[k] P) := by
  induction k generalizing P with
  | zero => simp
  | succ k ih => rw [List.replicate_succ,List.cons_append,walk,ih,Function.iterate_succ_apply]

lemma degree.iter (hp : degree w d P) (i : J) (k : ℕ) :
    degree w (d-k*w i) ((fwdDiff (unit i))^[k] P) := by
  intro s hs
  rw [← walk_repeat]
  apply hp
  simpa [List.sum_replicate] using (show d < k*w i + (s.map w).sum by omega)

lemma degree.vanish (hp : degree w d P) (i : J) {k : ℕ} (hk : d < k*w i) :
    (fwdDiff (unit i))^[k] P = 0 := by
  have h := hp (List.replicate k i ++ []) (by simpa [List.sum_replicate] using hk)
  rwa [walk_repeat,walk] at h

lemma degree.shift (hp : degree w d P) (i : J) (hi : 0 < w i) (r : ℕ) (y : Input J) :
    P (y+r • unit i) =
      ∑ k ∈ Finset.range (d+1), r.choose k • (fwdDiff (unit i))^[k] P y := by
  rw [shift_eq_sum_fwdDiff_iter (unit i) P r y]
  rcases le_total r d with h|h
  · apply Finset.sum_subset (Finset.range_mono (Nat.succ_le_succ h))
    intro k _ hk
    simp only [Finset.mem_range,not_lt] at hk
    rw [Nat.choose_eq_zero_of_lt (by omega : r < k),zero_smul]
  symm
  apply Finset.sum_subset (Finset.range_mono (Nat.succ_le_succ h))
  intro k _ hk
  simp only [Finset.mem_range,not_lt] at hk
  have hl : k ≤ k*w i := Nat.le_mul_of_pos_right k hi
  rw [hp.vanish i (k:=k) (by omega)]
  simp

def mask (s : Finset J) (z : Input J) : Input J := fun j => if j ∈ s then z j else 0

lemma mask_insert (s : Finset J) (i : J) (h : i ∉ s) (z : Input J) :
    mask (insert i s) z = mask s z + z i • unit i := by
  ext j
  by_cases hj : j = i
  · subst j; simp [mask,h,unit_at]
  simp [mask,hj,unit_at]

end NilpotentSystems
