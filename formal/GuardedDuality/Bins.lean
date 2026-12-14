import GuardedDuality.Witness

/-! # Small certificate: all 32 projection histograms, before the replication by 32 -/
namespace GuardedDuality.Witness

def row (i : Fin 8) := rows.get ⟨i.val,i.isLt⟩
def bin (S C : Finset Point) : ℕ :=
  ∑ i : Fin 8, if S ∩ (row i).1 = C then (row i).2 else 0

def bins (S : Finset Point) : Multiset ℕ :=
  ((Finset.univ : Finset (Finset Point)).val.map (bin S)).filter (· ≠ 0)

lemma weight : (∑ i : Fin 8, (row i).2) = 12 := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
lemma bins_check : ∀ S : Finset Point, bins S = ↑(fibers S) := by decide +kernel

end GuardedDuality.Witness
