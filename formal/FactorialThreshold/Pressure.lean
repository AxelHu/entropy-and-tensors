import FactorialThreshold.Flat

noncomputable section
namespace FactorialThreshold
open Finset Function Module ExteriorSieve
open scoped Classical

variable {K V W : Type} [Field K] [AddCommGroup V] [Module K V]
  [AddCommGroup W] [Module K W] {h : ℕ}

variable [FiniteDimensional K V] {r : ℕ}
  {s t : Finset (Submodule K V)} {A B H S : Submodule K V}

/-- Normalized excess multiplied by rC. -/
def pressure (s : Finset (Submodule K V)) (r k : ℕ) :=
   r * volume s k - width s * r.choose k

lemma increment (s : Finset (Submodule K V)) (h : ℕ) (hr : cod H = r) :
    width (insert H s) * r.choose (h+1) + r * volume s (h+1) ≤
      width s * r.choose (h+1) + r * volume (insert H s) (h+1) := by
  have h1 := price s H h
  rw [hr] at h1
  have h2 : cod (H ⊔ common s) ≤ r := hr ▸ cod_antitone le_sup_left
  have h3 : width (insert H s) + cod (H ⊔ common s) = r + width s := by
    rw [← hr, width, common_insert]
    exact cod_lattice H (common s)
  nlinarith only [Nat.mul_le_mul_left r h1, loose_gap h2 h,
    congrArg (fun n => n * r.choose (h+1)) h3]

lemma wider (hst : s ⊆ t) (ht : uniform t r) (h : ℕ) :
    width t * r.choose (h+1) + r * volume s (h+1) ≤
      width s * r.choose (h+1) + r * volume t (h+1) := by
  have aux (u : Finset (Submodule K V)) (h : ℕ) (hu : uniform (u ∪ s) r) :
      width (u ∪ s) * r.choose (h+1) + r * volume s (h+1) ≤
      width s * r.choose (h+1) + r * volume (u ∪ s) (h+1) := by
    induction u using Finset.induction_on with
    | empty => simp
    | @insert i u _ ih =>
      rw [insert_union] at hu ⊢
      have h3 := ih (fun _ h' => hu _ (mem_insert_of_mem h'))
      have h4 := increment (u ∪ s) h (hu i (mem_insert_self ..))
      omega
  have he : t ∪ s = t := union_eq_left.mpr hst
  simpa only [he] using aux t h (by rwa [he])

lemma baseline (hs : uniform s r) (h : ℕ) :
    width s * r.choose (h+1) ≤ r * volume s (h+1) := by
  have h1 := wider (empty_subset _) hs h
  have h2 : width (∅ : Finset (Submodule K V)) = 0 := by
    have h0 := cod_add (⊤ : Submodule K V)
    simp at h0
    simpa [width,common] using h0
  rw [h2,zero_mul,zero_add] at h1
  exact (Nat.le_add_right _ _).trans h1

lemma pressure_eq (hs : uniform s r) (h : ℕ) :
    pressure s r (h+1) + width s * r.choose (h+1) = r * volume s (h+1) :=
  Nat.sub_add_cancel (baseline hs h)

lemma pressure_mono (hst : s ⊆ t) (ht : uniform t r) (h : ℕ) :
    pressure s r (h+1) ≤ pressure t r (h+1) := by
  have := wider hst ht h
  unfold pressure
  omega


end FactorialThreshold
end
