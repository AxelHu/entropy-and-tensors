import CyclicCovers.Balanced

/-! The discrete balanced rounding theorem in profile form, suitable
for a decreasing sequence of codimensions. -/
namespace SliceDescent
open Finset CyclicCovers
variable {m d k : ℕ} {z : Fin d → ℕ → ℕ}

def stairs (m k : ℕ) (z : Fin d → ℕ → ℕ) (i : Fin d) (v : Fin k) : ℕ :=
  ((range (m+1)).filter fun t => v.val < z i t).card

lemma countFin {a k : ℕ} (h : a ≤ k) :
    ((univ : Finset (Fin k)).filter fun v => v.val < a).card = a := by
  conv_rhs => rw [← card_range a]
  apply card_bij (fun v _ => v.val)
  · exact fun v hv => mem_range.mpr (mem_filter.mp hv).2
  · exact fun _ _ _ _ he => Fin.ext he
  · intro j hj
    have e := mem_range.mp hj
    exact ⟨⟨j,by omega⟩,mem_filter.mpr ⟨mem_univ _,e⟩,rfl⟩

lemma stairs_eq (h : ∀ i t, t ≤ m → z i t ≤ k) (i : Fin d) :
    ∑ v : Fin k, stairs m k z i v = ∑ j ∈ range (m+1), z i j := by
  simp only [stairs, card_filter]
  rw [sum_comm]
  apply sum_congr rfl
  intro j hj
  rw [← card_filter]
  exact countFin (h i j (by simpa using hj))

lemma covers (he : ∀ i, ∀ t u, t ≤ u → u ≤ m → z i u ≤ z i t)
    (i : Fin d) {u : ℕ} (hu : u ≤ m) (v : Fin k) (hv : v.val < z i u) :
    u < stairs m k z i v := by
  have h : range (u+1) ⊆ (range (m+1)).filter fun t => v.val < z i t := by
    intro t ht
    have ht' := mem_range.mp ht
    exact mem_filter.mpr ⟨mem_range.mpr (by omega), hv.trans_le (he i t u (by omega) hu)⟩
  simpa [stairs] using card_le_card h

theorem descent_cost (hd : 2 ≤ d) (h : ∀ i t, t ≤ m → z i t ≤ k)
    (he : ∀ i, ∀ t u, t ≤ u → u ≤ m → z i u ≤ z i t)
    {C : ℕ} (hb : ∀ a : Fin d → ℕ, ∑ i, a i = m → C ≤ ∑ i, z i (a i)) :
    let L : ℤ := level d m
    (d:ℤ)*L*(L+1)*C ≤ 2*((d:ℤ)*L-m)*↑(∑ i, ∑ j ∈ range (m+1), z i j) := by
  have ht : Bound (stairs m k z) m C := by
    intro a ha e
    let b (i : Fin d) := (a i).toNat
    have he' (i : Fin d) : (b i : ℤ) = a i := Int.toNat_of_nonneg (ha _)
    have be : ∑ i, b i = m := by
      rw [← Int.natCast_inj, Nat.cast_sum]
      simpa only [he'] using e
    apply (show (C:ℤ) ≤ ↑(∑ i, z i (b i)) by exact_mod_cast hb b be).trans
    rw [Nat.cast_sum]
    apply sum_le_sum
    intro i _
    have hi : b i ≤ m := (single_le_sum (f := b) (fun _ _ => Nat.zero_le _) (mem_univ _)).trans_eq be
    have eq : ((univ : Finset (Fin k)).filter fun v => v.val < z i (b i)).card = z i (b i) := by
      exact countFin (h _ _ hi)
    conv_lhs => rw [← eq, card_filter]
    rw [Nat.cast_sum]
    apply sum_le_sum
    intro v _
    by_cases hv : v.val < z i (b i)
    · have hh : a i < (stairs m k z i v : ℤ) := by
        rw [← he']
        exact_mod_cast covers he i hi v hv
      simp [hv,hh]
    · simp [hv]; split <;> omega
  have hc := averaged hd ht
  simpa only [← Nat.cast_sum,stairs_eq h] using hc

end SliceDescent
