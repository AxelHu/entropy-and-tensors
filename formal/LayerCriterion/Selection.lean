import LayerCriterion.CountableSupport

/-! If the support conclusion fails, extract a triangular array. -/
namespace LayerCriterion.Chase
open Finset Function
noncomputable section
variable {R : Type*} [CommRing R] {I J : Type*}

def Shrinking (t : ℕ → R) : Prop := ∀ n m, n ≤ m → t n ∣ t m

def Bounded (t : ℕ → R) (u : I → J →₀ R) : Prop :=
  ∃ n : ℕ, ∃ F : Finset J, ∀ i j, j ∉ F → ∀ m : ℕ, t m ∣ t n * u i j

lemma extract {t : ℕ → R} (ht : Shrinking t) {u : I → J →₀ R}
    (notBounded : ¬ Bounded t u) :
    ∃ (v : ℕ → R) (i : ℕ → I) (j : ℕ → J), Injective i ∧ Injective j ∧
      Shrinking v ∧ (∀ r k, r < k → u (i r) (j k) = 0) ∧
      ∀ k, ¬ v (k+1) ∣ v k * u (i k) (j k) := by
  classical
  unfold Bounded at notBounded
  push Not at notBounded
  choose a b hab using notBounded
  choose m hm using fun n F => (hab n F).2
  let step : ℕ × Finset J → ℕ × Finset J :=
    fun p => (m p.1 p.2,p.2 ∪ (u (a p.1 p.2)).support)
  let z : ℕ → ℕ × Finset J := Nat.rec (0,∅) (fun _ p => step p)
  let n := fun k => (z k).1
  let F := fun k => (z k).2
  let i := fun k => a (n k) (F k)
  let j := fun k => b (n k) (F k)
  have bad (k : ℕ) : ¬ t (n (k+1)) ∣ t (n k) * u (i k) (j k) := hm _ _
  have ne (k : ℕ) : u (i k) (j k) ≠ 0 := fun e => bad k (by rw [e,mul_zero];exact dvd_zero _)
  have nm : Monotone n := monotone_nat_of_le_succ fun k => by
    by_contra! h
    exact bad k (dvd_mul_of_dvd_left (ht _ _ h.le) _)
  have fm : Monotone F := monotone_nat_of_le_succ fun k =>
    Finset.subset_union_left (s₁ := F k) (s₂ := (u (i k)).support)
  have off (r k : ℕ) (e : r < k) : u (i r) (j k) = 0 := by
    apply Finsupp.notMem_support_iff.mp
    intro h
    apply (hab (n k) (F k)).1
    exact fm (show r+1 ≤ k from e) (mem_union_right _ h)
  have ai (r k : ℕ) (e : r < k) : i r ≠ i k :=
    fun a => ne k (by rw [← a];exact off r k e)
  have bj (r k : ℕ) (e : r < k) : j r ≠ j k :=
    fun b => ne r (by rw [b];exact off r k e)
  exact ⟨fun k => t (n k),i,j,
    fun r k a => le_antisymm (le_of_not_gt fun h => ai _ _ h a.symm)
      (le_of_not_gt fun h => ai _ _ h a),
    fun r k b => le_antisymm (le_of_not_gt fun h => bj _ _ h b.symm)
      (le_of_not_gt fun h => bj _ _ h b),
    fun _ _ h => ht _ _ (nm h),off,bad⟩

end
end LayerCriterion.Chase
