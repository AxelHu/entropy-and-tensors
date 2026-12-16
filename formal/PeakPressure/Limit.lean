import PeakPressure.Cubic

/-! The two letter inequalities imply the upper box bound; all scales are eventually covered. -/
noncomputable section
open Finset
namespace PeakPressure
set_option maxHeartbeats 1200000
variable {ι : Type*}

open Filter

def upper (K : Set (ℝ × ℝ)) (s : ℝ) : Prop :=
  ∀ t : ℝ, s < t → ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
    ∀ P : Finset (ℝ × ℝ), separated P n → (∀ p ∈ P, p ∈ K) → (P.card:ℝ) ≤ dy (t*n)

namespace Family
variable [Fintype ι] {L : Family ι} {K : Set (ℝ × ℝ)} {s J R l U d : ℝ}

theorem upper_bound (cur : L.continues K) (hl : ∀ i, l ≤ L.B i) (hl0 : 0 < l)
    (ha0 : ∀ i, 0 ≤ L.A i) (ha : ∀ i, L.A i ≤ U) (hb : ∀ i, L.B i ≤ U) (hu : 0 ≤ U)
    (cover : ∀ e : ℝ, 0 < e → ∃ C : ℝ, 0 ≤ C ∧ profile K (d+e) C)
    (r : 0 ≤ R) (hR : ∀ p ∈ K, ∀ q ∈ K, |p.2-q.2| ≤ R) (hs : 0 ≤ s)
    (hj : 0 ≤ J) (hJ : ∀ i, |L.c i| ≤ dy (-L.B i) * J)
    (hf : ∑ i, dy (-front L.A L.B s i) ≤ 1)
    (hg : ∑ i, dy (-back L.A L.B s d i) ≤ 1) : upper K s := by
  intro t ht
  let e := (t-s)/2
  have he : 0 < e := by unfold e; linarith
  have hf' : ∑ i, dy (-front L.A L.B (s+e) i) ≤ 1 :=
    (sum_le_sum (fun i _ => dy_mono (neg_le_neg (front_inc ha0
      (fun i => hl0.le.trans (hl i)) he.le i)))).trans hf
  have hg' : ∑ i, dy (-back L.A L.B (s+e) (d+e) i) ≤ 1 :=
    (sum_le_sum (fun i _ => dy_mono (neg_le_neg (back_inc ha0 he.le i)))).trans hg
  obtain ⟨T,hT⟩ := exists_nat_ge (1/l)
  obtain ⟨C,hc,hc'⟩ := cover e he
  have ht' := cubic_negligible (K₀ C R J U (s+e) T) he
  obtain ⟨N,hN⟩ := eventually_atTop.mp (ht'.and (eventually_ge_atTop 1))
  refine ⟨N, ?_⟩
  intro n hn P hp hK
  have hn' : (n:ℝ) ≤ ((n*T : ℕ):ℝ)*l := by
    rw [Nat.cast_mul,mul_assoc]
    simpa using mul_le_mul_of_nonneg_left ((div_le_iff₀ hl0).mp hT) (Nat.cast_nonneg (α:=ℝ) n)
  obtain ⟨hne,hn1⟩ := hN n hn
  refine (peak_bound cur hl ha hb hu (Nat.cast_nonneg n) hn' hc' r hR hc
    (add_nonneg hs he.le) hj hJ hf' hg' hp hK).trans ?_
  refine (cubic_bound hc r hj hn1 T).trans ?_
  exact (mul_le_mul_of_nonneg_right hne (dy_pos _).le).trans
    (le_of_eq (by rw [dy_scale];congr 1;unfold e;ring))

end Family

end PeakPressure
