import CyclicCovers.Deficits

/-! Sum the deficit/surplus inequalities with no upper bound on demands. -/
namespace CyclicCovers.Sparse
open Finset
variable {V I : Type*} [Fintype V] [DecidableEq V] [Fintype I]
  {H : Finset (Finset V)} {Γ : Finset V → (V → I) → Prop}
  {b : Finset V → ℕ} {a : V → ℕ} {w : V → I → ℕ} {K A r : ℕ}

lemma counts (f : I → ℕ) (M : ℕ) :
    ∑ k ∈ range M, (univ.filter fun i => k < f i).card =
      ∑ i, ((range M) ∩ range (f i)).card := by
  simp only [card_filter]
  rw [sum_comm]
  apply sum_congr rfl
  intro i _
  rw [← card_filter]
  exact congrArg card (by ext j; simp)

lemma counts_le (f : I → ℕ) (M : ℕ) :
    ∑ k ∈ range M, (univ.filter fun i => k < f i).card ≤ ∑ i, f i := by
  rw [counts]
  apply sum_le_sum
  exact fun _ _ => le_trans (card_le_card inter_subset_right) (card_range _).le

lemma counts_eq (f : I → ℕ) (M : ℕ) (hf : ∀ i, f i ≤ M) :
    ∑ k ∈ range M, (univ.filter fun i => k < f i).card = ∑ i, f i := by
  rw [counts]
  apply sum_congr rfl
  exact fun i _ => by rw [inter_eq_right.mpr (range_mono (hf i)),card_range]

def weight (w : V → I → ℕ) := ∑ v, ∑ i, w v i

lemma one_charge (hr : Fintype.card V < r) (hx : Expands H Γ K A)
    (hw : MeetsLift H Γ b w) (ha : Tight H b a)
    (hc : ∀ v, (univ.filter fun i => w v i < a v).card < K)
    (v : V) : A * (∑ i, minus w a v i) ≤ r * weight (plus w a) := by
  let M := ∑ i, minus w a v i
  have hq := sum_le_sum (s := range M) (fun k _ => layer hr hx hw ha hc v k)
  rw [← mul_sum,sum_comm] at hq
  have he : ∑ k ∈ range M, (lows w a k v).card = ∑ i, minus w a v i :=
    counts_eq _ _ fun i => single_le_sum (fun _ _ => Nat.zero_le _) (mem_univ i)
  rw [he] at hq
  apply hq.trans
  rw [weight,mul_sum]
  apply sum_le_sum
  intro u _
  rw [mul_sum]
  exact counts_le (fun i => r * plus w a u i) M

theorem double (hr : Fintype.card V < r) (hx : Expands H Γ K (2*r*r))
    (hw : MeetsLift H Γ b w) (ha : Tight H b a)
    (hc : ∀ v, (univ.filter fun i => w v i < a v).card < K) :
    2 * weight (minus w a) ≤ weight (plus w a) := by
  have h := sum_le_sum (s := univ) (fun v _ => one_charge hr hx hw ha hc v)
  rw [← mul_sum,sum_const,card_univ,smul_eq_mul] at h
  have hh : 2*r*r*weight (minus w a) ≤ r*(r * weight (plus w a)) :=
    h.trans (Nat.mul_le_mul_right _ hr.le)
  have hp : 0 < r := by omega
  apply le_of_mul_le_mul_left _ (Nat.mul_pos hp hp)
  nlinarith only [hh]

omit [DecidableEq V] in
theorem balance (a : V → ℕ) (w : V → I → ℕ) :
    weight w + weight (minus w a) =
      Fintype.card I * ∑ v, a v + weight (plus w a) := by
  unfold weight
  rw [← sum_add_distrib,mul_sum,← sum_add_distrib]
  apply sum_congr rfl
  intro v _
  rw [← sum_add_distrib, show Fintype.card I * a v = ∑ _i : I, a v by simp,← sum_add_distrib]
  apply sum_congr rfl
  intro i _
  unfold minus plus
  omega

end CyclicCovers.Sparse
