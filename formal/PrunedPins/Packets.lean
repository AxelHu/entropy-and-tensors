import PrunedPins.Tests

/-! Surviving packets and their compact union. -/
open Finset
namespace PrunedPins
set_option maxHeartbeats 1200000

open Filter Topology Metric
noncomputable section

def Good (n : ℕ) (P : Finset Pair) : Prop :=
  P ⊆ grid n ∧ 2^(15*n) ≤ P.card ∧
  ∀ m, n ≤ m → m < 6*n → ∃ b, ∀ u ∈ P, ¬ Hits b (Q m * obs (task m) (pt n u))

theorem exists_good (n : ℕ) : ∃ P, Good n P := by
  obtain ⟨P,g,p,q⟩ := prune (grid n)
    (fun i u => Q (n+i) * obs (task (n+i)) (pt n u)) (5*n)
  refine ⟨P,g,?_,?_⟩
  · have h : (grid n).card = 2^(5*n)*2^(15*n) := by
      rw [grid,card_product,card_range,← pow_add,show B = 2^10 by decide,
        ← pow_mul,← pow_add]
      congr 1;omega
    rw [h] at p
    exact le_of_mul_le_mul_left p (by positivity)
  · intro m h h'
    have e := q (m-n) (by omega)
    rw [Nat.add_sub_of_le h] at e
    exact e

def packet (n : ℕ) := (exists_good n).choose
theorem chosen (n : ℕ) : Good n (packet n) := (exists_good n).choose_spec

def layer (k : ℕ) := (packet (8^k)).image (pt (8^k))
def F : Set Plane := {x | x = 0 ∨ ∃ k, ∃ u ∈ packet (8^k), x = pt (8^k) u}
theorem zero_mem : 0 ∈ F := Or.inl rfl
theorem in_F (k : ℕ) {u : Pair} (h : u ∈ packet (8^k)) : pt (8^k) u ∈ F :=
  Or.inr ⟨k,u,h,rfl⟩

theorem countable : F.Countable := by
  have h : F ⊆ insert 0 (⋃ k : ℕ, (↑(layer k) : Set Plane)) := by
    rintro _ (rfl|⟨k,u,hu,rfl⟩)
    · exact Set.mem_insert _ _
    · exact Set.mem_insert_of_mem _ (Set.mem_iUnion.mpr ⟨k,mem_image_of_mem _ hu⟩)
  exact ((Set.countable_iUnion fun k => (layer k).countable_toSet).insert _).mono h

theorem compact : IsCompact F := by
  classical
  rw [isCompact_iff_finite_subcover]
  intro ι U hU h
  obtain ⟨i,hi⟩ := Set.mem_iUnion.mp (h zero_mem)
  obtain ⟨r,hr,g⟩ := Metric.mem_nhds_iff.mp ((hU i).mem_nhds hi)
  obtain ⟨N,hN⟩ := (qinf.eventually (eventually_gt_atTop (2/r))).exists
  let early := (range N).biUnion layer
  have he : (early : Set Plane) ⊆ F := by
    intro p hp
    obtain ⟨k,_,hk⟩ := mem_biUnion.mp hp
    obtain ⟨u,hu,rfl⟩ := mem_image.mp hk
    exact in_F k hu
  obtain ⟨S,hS⟩ := early.finite_toSet.isCompact.elim_finite_subcover U hU (he.trans h)
  refine ⟨insert i S,?_⟩
  intro x hx
  rcases hx with rfl|⟨k,u,hu,rfl⟩
  · exact Set.mem_iUnion₂.mpr ⟨i,mem_insert_self _ _,hi⟩
  by_cases t : k < N
  · have he' : pt (8^k) u ∈ early :=
      mem_biUnion.mpr ⟨k,mem_range.mpr t,mem_image_of_mem _ hu⟩
    obtain ⟨j,hj,w⟩ := Set.mem_iUnion₂.mp (hS he')
    exact Set.mem_iUnion₂.mpr ⟨j,mem_insert_of_mem hj,w⟩
  · refine Set.mem_iUnion₂.mpr ⟨i,mem_insert_self _ _,g ?_⟩
    apply mem_ball.mpr
    refine lt_of_le_of_lt (pt_small ((chosen _).1 hu)) ?_
    have hn : N ≤ 8^k := le_trans (le_of_not_gt t) (Nat.lt_pow_self (by decide)).le
    have eq := (div_lt_iff₀ hr).mp (hN.trans_le (qmono hn))
    apply (div_lt_iff₀ (pow_pos (qp _) _)).mpr
    nlinarith [mul_le_mul_of_nonneg_left
      (le_self_pow₀ (qo (8^k)) (show (2:ℕ) ≠ 0 by decide)) hr.le]

theorem separated_dates {k l m : ℕ} (h : 8^k ≤ m) (v : m < 6*8^k)
    (p : 8^l ≤ m) (q : m < 6*8^l) : k = l := by
  rcases lt_trichotomy k l with g|g|g
  · have u := pow_le_pow_right₀ (show 1 ≤ (8:ℕ) by decide) (show k+1 ≤ l from g)
    rw [pow_succ] at u;omega
  · exact g
  · have u := pow_le_pow_right₀ (show 1 ≤ (8:ℕ) by decide) (show l+1 ≤ k from g)
    rw [pow_succ] at u;omega

theorem avoids (j : ℕ) : ∃ N : ℕ, ∀ m ≥ N, task m = j →
    ∃ b, ∀ x ∈ F, ¬ Hits b (Q m * obs j x) := by
  obtain ⟨N,hN⟩ := late_small j
  refine ⟨N,?_⟩
  intro m hm e
  have hh : ∃ b, ∀ k : ℕ, 8^k ≤ m → m < 6*8^k →
      ∀ u ∈ packet (8^k), ¬ Hits b (Q m * obs j (pt (8^k) u)) := by
    by_cases t : ∃ k : ℕ, 8^k ≤ m ∧ m < 6*8^k
    · obtain ⟨k,p,q⟩ := t
      obtain ⟨b,hb⟩ := (chosen (8^k)).2.2 m p q
      rw [e] at hb
      refine ⟨b,?_⟩
      intro l r s
      rw [← separated_dates p q r s]
      exact hb
    · exact ⟨false,fun k p q => False.elim (t ⟨k,p,q⟩)⟩
  obtain ⟨b,hb⟩ := hh
  refine ⟨b,?_⟩
  rintro _ (rfl|⟨k,u,hu,rfl⟩)
  · rw [obs_zero,mul_zero]
    exact miss_near _ (i := 0) (by norm_num) (by norm_num)
  by_cases p : 8^k ≤ m
  · rcases lt_or_ge m (6*8^k) with q|q
    · exact hb k p q u hu
    · exact old_miss _ _ _ _ _ q
  · exact hN m hm _ (lt_of_not_ge p) _ ((chosen _).1 hu) b
end

end PrunedPins
