import SpectralFlags.Blocks

/-! Every complete subgroup flag admits a positive integral rank schedule. -/
noncomputable section
namespace SpectralFlags
open Finset
open scoped Classical
variable {C : Type*} [AddCommGroup C] [Fintype C] {p n : ℕ}
variable (V : ℕ → AddSubgroup C) (a : ℕ → ℤ)

def raw (p k : ℕ) (v : C) : ℤ :=
  ∑ i ∈ range k, a (i+1) * block p (V (i+1)) v

lemma surplus (hp : Nat.Prime p) (init : V 0 = ⊥)
    (flag : ∀ i < n, ∀ x ∈ V (i+1), p • x ∈ V i)
    (pos : ∀ i, 0 < a i) (sep : ∀ i < n, reserve p C * a (i+1) ≤ a i)
    {v : C} (nz : v ≠ 0) (k : ℕ) (hk : k ≤ n) :
    a k * present (V k) v ≤ raw V a p k v := by
  induction k with
  | zero => simp [present,raw,init,nz]
  | succ k ih =>
    have e := debt hp _ _ (flag k (by omega)) v
    have l := mul_le_mul_of_nonneg_left e (pos (k+1)).le
    have h : reserve p C * a (k+1) * present (V k) v ≤ raw V a p k v := by
      refine (mul_le_mul_of_nonneg_right (sep k (by omega)) ?_).trans (ih (by omega))
      unfold present; split <;> simp
    unfold raw
    rw [sum_range_succ]
    refine le_trans ?_ (add_le_add h l)
    exact le_of_eq (by ring)

def count (p n : ℕ) (v : C) : ℕ :=
  if v = 0 then 0 else (raw V a p n v).toNat

def schedule (p n : ℕ) (χ : AddChar C ℂ) : ℤ :=
  ∑ i ∈ range n, a (i+1) * (((p:ℤ)-1) * Fintype.card (V (i+1)) * hits (V (i+1)) χ)

/-- Exact integral realization by sums of cyclic log-orders, simultaneously for
all characters on the same group. Only the prescribed flag enters the counts. -/
theorem realize (hp : Nat.Prime p) (ann : ∀ x : C, p^n • x = 0)
    (init : V 0 = ⊥) (full : V n = ⊤)
    (flag : ∀ i < n, ∀ x ∈ V (i+1), p • x ∈ V i)
    (pos : ∀ i, 0 < a i) (sep : ∀ i < n, reserve p C * a (i+1) ≤ a i) :
    (∀ v : C, v ≠ 0 → 0 < count V a p n v) ∧
    ∀ χ : AddChar C ℂ, ∑ v : C, count V a p n v * level χ p n v =
      schedule V a p n χ := by
  have high {v : C} (nz : v ≠ 0) : 0 < raw V a p n v := by
    have h := surplus V a hp init flag pos sep nz n le_rfl
    simpa [full,present] using lt_of_lt_of_le
      (show 0 < a n * present (V n) v by simpa [full,present] using pos n) h
  refine ⟨fun v nz => by simpa [count,nz] using high nz,fun χ => ?_⟩
  have cast (v : C) : count V a p n v * level χ p n v =
      raw V a p n v * level χ p n v := by
    by_cases nz : v = 0
    · subst v; simp [level,killed,χ.map_zero_eq_one]
    · rw [count,if_neg nz,Int.toNat_of_nonneg (high nz).le]
  simp_rw [cast,raw,sum_mul]
  rw [sum_comm]
  refine sum_congr rfl fun i hi => ?_
  rw [← block_sum hp ann, mul_sum]
  exact sum_congr rfl fun v _ => mul_assoc _ _ _

end SpectralFlags
