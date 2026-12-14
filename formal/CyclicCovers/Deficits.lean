import CyclicCovers.Quantiles

/-! A deficit of size greater than k on any copy at a tight edge
forces a surplus greater than k/r elsewhere on every extension. -/
namespace CyclicCovers.Sparse
open Finset
variable {V I : Type*} [Fintype V] [DecidableEq V] [Fintype I]
  {H : Finset (Finset V)} {Γ : Finset V → (V → I) → Prop}
  {b : Finset V → ℕ} {a : V → ℕ} {w : V → I → ℕ} {K A r : ℕ}

def minus (w : V → I → ℕ) (a : V → ℕ) (v : V) (i : I) := a v - w v i
def plus (w : V → I → ℕ) (a : V → ℕ) (v : V) (i : I) := w v i - a v

def lows (w : V → I → ℕ) (a : V → ℕ) (k : ℕ) (v : V) :=
  univ.filter fun i => k < minus w a v i
def highs (w : V → I → ℕ) (a : V → ℕ) (r k : ℕ) (v : V) :=
  univ.filter fun i => k < r * plus w a v i

lemma charge {v : V} {e : Finset V} {x : V → I} {k : ℕ}
    (hr : Fintype.card V < r) (he : ∑ u ∈ e, a u = b e)
    (hv : v ∈ e) (hf : b e ≤ ∑ u ∈ e, w u (x u)) (hs : x v ∈ lows w a k v) :
    ∃ u ∈ e.erase v, x u ∈ highs w a r k u := by
  by_contra! h
  have hc : ∑ u ∈ e.erase v, r * w u (x u) ≤ ∑ u ∈ e.erase v, (r * a u + k) := by
    apply sum_le_sum
    intro u hu
    have hh : r * (w u (x u) - a u) ≤ k :=
      le_of_not_gt (fun ht => h u hu (mem_filter.mpr ⟨mem_univ _,ht⟩))
    rw [Nat.mul_sub] at hh
    omega
  rw [sum_add_distrib,sum_const,smul_eq_mul,← mul_sum,← mul_sum] at hc
  have ht : (e.erase v).card * k ≤ r * k :=
    Nat.mul_le_mul_right _ ((card_le_univ _).trans hr.le)
  have hw : w v (x v) + k < a v := by
    have h' := (mem_filter.mp hs).2
    unfold minus at h'
    omega
  have hh := Nat.mul_lt_mul_of_pos_left hw (by omega : 0 < r)
  rw [Nat.mul_add] at hh
  rw [← he,← add_sum_erase _ a hv,← add_sum_erase _ (fun u => w u (x u)) hv] at hf
  have h' := Nat.mul_le_mul_left r hf
  rw [Nat.mul_add,Nat.mul_add] at h'
  omega

theorem layer (hr : Fintype.card V < r) (hx : Expands H Γ K A)
    (hw : MeetsLift H Γ b w) (ha : Tight H b a)
    (hc : ∀ v, (univ.filter fun i => w v i < a v).card < K)
    (v : V) (k : ℕ) :
    A * (lows w a k v).card ≤ ∑ u, (highs w a r k u).card := by
  by_cases h₀ : (lows w a k v).card = 0
  · simp only [h₀,mul_zero,Nat.zero_le]
  have h₁ : (lows w a k v).card < K := by
    apply lt_of_le_of_lt (card_le_card ?_) (hc v)
    intro i hi
    have h := (mem_filter.mp hi).2
    unfold minus at h
    exact mem_filter.mpr ⟨mem_univ _,by omega⟩
  obtain ⟨i,hi⟩ := card_pos.mp (Nat.pos_of_ne_zero h₀)
  have h := (mem_filter.mp hi).2
  unfold minus at h
  obtain ⟨e,he,hv,ht⟩ := ha v (by omega)
  by_contra! hn
  have hs : ∑ u ∈ e.erase v, (highs w a r k u).card ≤ A * (lows w a k v).card :=
    le_trans (sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => Nat.zero_le _)) hn.le
  obtain ⟨x,hg,hp,hm⟩ := hx e he v hv _ (Nat.pos_of_ne_zero h₀) h₁ _ hs
  obtain ⟨u,hu,hq⟩ := charge hr ht hv (hw _ he _ hg) hp
  exact hm u hu hq

end CyclicCovers.Sparse
