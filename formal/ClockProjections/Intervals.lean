import ClockProjections.Transport

/-! Passing from per-time return bounds to the finite transport theorem using disjoint blocks at each layer. -/

noncomputable section
namespace ClockProjections
open Finset
open scoped Classical

variable {ι : Type*} [Fintype ι]

variable {x : ℕ → Row ι} {a b : ι} {Ω : Finset ℕ} {Q δ : ℝ} {M K N : ℕ}
    {D : Finset (Row ι)} {d : ℕ → ℕ → Row ι}

def Near (a b : ι) (Q : ℝ) (d : ℕ → ℕ → Row ι)
    (Ω : Finset ℕ) (M t : ℕ) : Finset ℕ :=
  Ω.filter fun s => t < s ∧ s < t + M ∧ Q * ‖d t s a - d t s b‖ < 1

lemma block_width {s t : ℕ} (h : 0 < M) (hs : s / M = t / M) : s < t+M := by
  apply (Nat.lt_mul_div_succ s h).trans_le
  rw [hs,mul_add,mul_one,mul_comm M]
  exact Nat.add_le_add_right (Nat.div_mul_le_self _ _) _

omit [Fintype ι] in
lemma blocks (hN : Ω ⊆ range N) (h : 0 < M)
    (hprod : ∀ t ∈ Ω, ∀ s ∈ Ω, t < s → s < t+M → d t s ∈ D ∧ x s = d t s * x t)
    (hne : ∀ t ∈ Ω, (Near a b Q d Ω M t).card ≤ K) :
    MissBound x a b Q D Ω ((N / M + 1) * (K + 1)) := by
  intro A hA
  let L := A.filter (fun t => ¬ Hit x a b Q D A t)
  let f (j : ℕ) := L.filter (fun t => t / M = j)
  have cover : L ⊆ (range (N / M + 1)).biUnion f := by
    intro t ht
    have ht' : t < N := mem_range.mp (hN (hA (mem_filter.mp ht).1))
    exact mem_biUnion.mpr ⟨t/M,mem_range.mpr (Nat.lt_succ_of_le
      (Nat.div_le_div_right ht'.le)),mem_filter.mpr ⟨ht,rfl⟩⟩
  have key (j : ℕ) : (f j).card ≤ K + 1 := by
    by_cases he : (f j).Nonempty
    · let t := (f j).min' he
      have ht : t ∈ f j := min'_mem _ _
      have ht' := mem_filter.mp ht
      obtain ⟨htA,htm⟩ := mem_filter.mp ht'.1
      have hs : f j ⊆ insert t (Near a b Q d Ω M t) := by
        intro s hs
        obtain ⟨hsL,hjs⟩ := mem_filter.mp hs
        have hsA := (mem_filter.mp hsL).1
        have hts : t ≤ s := min'_le _ s hs
        rcases hts.eq_or_lt with e | e
        · exact mem_insert.mpr (.inl e.symm)
        have hsm := block_width h (hjs.trans ht'.2.symm)
        obtain ⟨hd,hx⟩ := hprod t (hA htA) s (hA hsA) e hsm
        refine mem_insert.mpr (.inr (mem_filter.mpr ⟨hA hsA,e,hsm,?_⟩))
        exact lt_of_not_ge fun hg => htm ⟨d t s,hd,hg,s,hsA,hx⟩
      exact (card_le_card hs).trans ((card_insert_le _ _).trans
        (Nat.add_le_add_right (hne t (hA htA)) 1))
    rw [not_nonempty_iff_eq_empty.mp he,card_empty]
    exact Nat.zero_le _
  refine (card_le_card cover).trans (card_biUnion_le.trans ?_)
  simpa only [card_range,smul_eq_mul] using sum_le_card_nsmul
    (range (N / M + 1)) (fun i => (f i).card) (K+1) (fun i _ => key i)

def price (N : ℕ) (M K : ℕ → ℕ) (j : ℕ) : ℕ :=
  (N/M j + 1) * (K j+1)

theorem interval_transport {U : Finset (Row ι)} {Λ : ℕ → Finset (Row ι)}
    {L R : ℕ → ℕ}
    (hN : Ω ⊆ range N) (hq : 2 ≤ Q) (hc : (Fintype.card ι : ℝ) ≤ Q)
    (hx : ∀ t ∈ Ω, Small (x t) Q) (ha : ∀ t ∈ Ω, 1 ≤ Q * ‖x t a‖)
    (hU : ∀ u ∈ U, Small u Q) (hd : 0 ≤ δ)
    (hD : ∀ j < Fintype.card ι, ∀ w ∈ Λ j, Small w Q)
    (hL : ∀ j < Fintype.card ι, 0 < L j)
    (hprod : ∀ j < Fintype.card ι, ∀ t ∈ Ω, ∀ s ∈ Ω,
       t < s → s < t + L j → d t s ∈ Λ j ∧ x s = d t s * x t)
    (hne : ∀ j < Fintype.card ι, ∀ t ∈ Ω, (Near a b Q d Ω (L j) t).card ≤ R j)
    (hδ : ceiling Q (Fintype.card ι) ^ 8 * δ ≤ 1) :
    (Ω.filter (fun t => ¬ Split a b U δ (3/Q) (x t))).card ≤
       loss U Λ (price N L R) (Fintype.card ι) :=
  finite_transport hq hc hx ha hU hd hD (fun j hj =>
    blocks hN (hL j hj) (hprod j hj) (hne j hj)) hδ

end ClockProjections
