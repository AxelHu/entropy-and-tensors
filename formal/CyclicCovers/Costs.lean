import CyclicCovers.Lifting

/-! The ordinary cost of a cyclic lift is at most the total interval
length. Invariant covers correspond, at cost scaled by N, to base covers. -/
namespace CyclicCovers
open Finset
variable {I V : Type*} {N : ℕ} [NeZero N] [Fintype I] [Fintype V]

def segments (N : ℕ) [NeZero N] (w : I → V → ℕ) (i : I) :
    Finset (V × ZMod N) := univ.filter fun p => p.2.val < w i p.1

omit [Fintype I] in
lemma hit_segments (N : ℕ) [NeZero N] (H : (I → V) → Prop) (w : I → V → ℕ) :
    Hits (lift N H w) (segments N w) := by
  intro e he
  obtain ⟨i,hi⟩ := he.2 0
  exact ⟨i,mem_filter.mpr ⟨mem_univ _,by simpa only [add_zero] using hi⟩⟩

lemma count_segment {m : ℕ} (h : m ≤ N) :
    (∑ t : ZMod N, if t.val < m then 1 else 0 : ℕ) = m := by
  rw [← card_filter]
  conv_rhs => rw [← card_range m]
  apply card_bij (fun t _ => t.val)
  · exact fun _ ht => mem_range.mpr (mem_filter.mp ht).2
  · exact fun _ _ _ _ he => ZMod.val_injective N he
  · intro j hj
    have ht := mem_range.mp hj
    have eu := ZMod.val_natCast_of_lt (ht.trans_le h)
    exact ⟨(j : ZMod N),mem_filter.mpr ⟨mem_univ _,eu.symm ▸ ht⟩,eu⟩

theorem cost_segments {w : I → V → ℕ} (h : ∀ i v, w i v ≤ N) :
    cost (segments N w) = ∑ i, ∑ v, w i v := by
  apply sum_congr rfl
  intro i _
  rw [segments,card_filter,Fintype.sum_prod_type]
  exact sum_congr rfl (fun v _ => count_segment (h i v))

def full (N : ℕ) [NeZero N] (C : I → Finset V) (i : I) : Finset (V × ZMod N) :=
  C i ×ˢ univ

omit [Fintype V] in
lemma cost_full (N : ℕ) [NeZero N] (C : I → Finset V) :
    cost (full N C) = cost C * N := by
  simp only [cost,full,card_product,card_univ,ZMod.card,Finset.sum_mul]

omit [Fintype I] [Fintype V] in
lemma full_invariant (N : ℕ) [NeZero N] (C : I → Finset V) :
    Invariant (full N C) :=
  fun _ _ _ _ h => mem_product.mpr ⟨(mem_product.mp h).1,mem_univ _⟩

omit [Fintype I] [Fintype V] in
lemma full_hits (N : ℕ) [NeZero N] {C : I → Finset V} {H : (I → V) → Prop}
    (h : Hits H C) (w : I → V → ℕ) : Hits (lift N H w) (full N C) := by
  intro e he
  obtain ⟨i,hi⟩ := h _ he.1
  exact ⟨i,mem_product.mpr ⟨hi,mem_univ _⟩⟩

theorem reduce {H : (I → V) → Prop} {w : I → V → ℕ}
    (hw : ∀ e, H e → N ≤ ∑ i, w i (e i))
    {C : I → Finset (V × ZMod N)} (hi : Invariant C) (hc : Hits (lift N H w) C) :
    ∃ D, Hits H D ∧ C = full N D := by
  classical
  let D (i : I) := univ.filter fun v => (v,(0:ZMod N)) ∈ C i
  have eq : C = full N D := by
    funext i
    ext ⟨v,t⟩
    simp only [full,D,mem_product,mem_filter,mem_univ,true_and,and_true]
    exact ⟨fun h => by simpa using hi i v t (-t) h,fun h => by simpa using hi i v 0 t h⟩
  refine ⟨D,?_,eq⟩
  intro e he
  obtain ⟨b,hb⟩ := projects hw he
  obtain ⟨i,h⟩ := hc _ hb
  rw [eq] at h
  exact ⟨i,(mem_product.mp h).1⟩

end CyclicCovers
