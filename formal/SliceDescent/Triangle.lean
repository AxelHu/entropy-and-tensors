import SliceDescent.Slots

/-! A triangular array lemma. Each conditioned block contains a perfect
pair in slots p,q whenever all other slots are nonzero. -/
namespace SliceDescent
open Finset Module
noncomputable section
variable {I : Type*} [Fintype I] [DecidableEq I] {p q : I} {n : ℕ}

theorem triangle (hp : p ≠ q) {D : ℕ} (z : I → ℕ → ℕ)
    (h : ∀ a : I → ℕ, ∑ i, a i = n-1 →
      (∀ i ∈ rest p q, z i (a i) < D) → D ≤ z p (a p) + z q (a q)) :
    n*D ≤ ∑ i, ∑ j ∈ range n, z i j := by
  by_contra! ht
  let B (i : I) := ∑ j ∈ range n, z i j
  have ex (i : I) : ∃ j, j < n ∧ z i j < D := by
    have h' : B i < n*D := lt_of_le_of_lt
      (single_le_sum (f := B) (fun _ _ => Nat.zero_le _) (mem_univ i)) ht
    have e' : ∑ _ ∈ range n, D = n*D := by simp
    rw [← e'] at h'
    obtain ⟨j,hj,hz⟩ := exists_lt_of_sum_lt h'
    exact ⟨j,mem_range.mp hj,hz⟩
  let a (i : I) := Nat.find (ex i)
  have ha (i : I) : a i < n ∧ z i (a i) < D := Nat.find_spec (ex i)
  have hb (i : I) : a i*D ≤ B i := by
    have le : ∑ _ ∈ range (a i), D ≤ ∑ j ∈ range (a i), z i j := by
      apply sum_le_sum
      intro j hj
      have hx := mem_range.mp hj
      exact le_of_not_gt fun e => Nat.find_min (ex i) hx ⟨hx.trans (ha i).1,e⟩
    simp only [sum_const,card_range,smul_eq_mul] at le
    exact le.trans (sum_le_sum_of_subset (range_mono (ha i).1.le))
  let k := ∑ i ∈ rest p q, a i
  let m := n-k
  have lower : k*D ≤ ∑ i ∈ rest p q, B i := by
    rw [show k = ∑ i ∈ rest p q, a i from rfl,sum_mul]
    exact sum_le_sum fun i _ => hb i
  have two : m*D ≤ B p + B q := by
    have le : ∑ _ ∈ range m, D ≤ ∑ j ∈ range m, (z p j + z q (m-1-j)) := by
      apply sum_le_sum
      intro j hj
      have he := mem_range.mp hj
      have eq : ∑ i, fork p q a j (m-1-j) i = n-1 := by
        rw [fork_sum hp]
        change j + (m-1-j) + k = n-1
        unfold m at *
        omega
      have hh := h _ eq (fun i hi => by rw [fork_at a _ _ hi]; exact (ha i).2)
      simpa [fork,hp.symm] using hh
    rw [sum_add_distrib,sum_range_reflect,sum_const,card_range,smul_eq_mul] at le
    have e := range_mono (Nat.sub_le n k)
    exact le.trans (Nat.add_le_add (sum_le_sum_of_subset e) (sum_le_sum_of_subset e))
  change ∑ i, B i < n*D at ht
  rw [split_slots hp] at ht
  have hle := Nat.add_le_add two lower
  rw [← Nat.add_mul] at hle
  have hh : n ≤ m+k := by unfold m; omega
  exact (not_lt_of_ge ((Nat.mul_le_mul_right D hh).trans hle)) ht

end
end SliceDescent
