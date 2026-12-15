import ClockProjections.Intervals

/-! An explicit sum of products for the exception count and selection of a single successful split. -/

noncomputable section
namespace ClockProjections
open Finset
open scoped Classical

variable {ι : Type*} [Fintype ι]

variable {T : Type*} {x : T → Row ι} {a b : ι} {Ω : Finset T}
    {U : Finset (Row ι)} {δ η : ℝ}

def bill (U : Finset (Row ι)) (D : ℕ → Finset (Row ι))
    (m : ℕ → ℕ) (n : ℕ) : ℕ :=
  ∑ j ∈ range n, m j * ∏ k ∈ (range n).filter (j < ·), width U (D k)

lemma loss_eq_bill (U : Finset (Row ι)) (D : ℕ → Finset (Row ι))
    (m : ℕ → ℕ) (n : ℕ) : loss U D m n = bill U D m n := by
  induction n with
  | zero => simp [loss,bill]
  | succ n ih =>
    rw [loss,ih,bill,bill,sum_range_succ,add_comm]
    have hzero : ((range (n+1)).filter (n < ·)) = ∅ := by
      ext i
      simp only [mem_filter,mem_range,notMem_empty,iff_false]
      omega
    rw [hzero,prod_empty,mul_one,mul_sum]
    congr 1
    apply sum_congr rfl
    intro j hj
    rw [range_add_one,filter_insert,if_pos (mem_range.mp hj),prod_insert]
    · ring
    exact fun h => (Nat.lt_irrefl _ (mem_range.mp (mem_filter.mp h).1))

def Works (a b : ι) (U : Finset (Row ι)) (δ η : ℝ)
    (x : Row ι) (S : Finset ι) : Prop :=
  Separates S a b ∧ ∀ u ∈ U, ‖evalR u x‖ ≤ δ → ‖evalR u (mask S x)‖ ≤ η

theorem common_cut {m : ℕ}
    (hbad : (Ω.filter (fun t => ¬ Split a b U δ η (x t))).card ≤ m)
    (hgood : m < Ω.card) :
    ∃ S : Finset ι, Separates S a b ∧
      Ω.card ≤ m + 2^Fintype.card ι *
        (Ω.filter (fun t => Works a b U δ η (x t) S)).card := by
  let I := (univ : Finset ι).powerset
  let f (S : Finset ι) := Ω.filter (fun t => Works a b U δ η (x t) S)
  have hi : I.Nonempty := ⟨∅,mem_powerset.mpr (empty_subset _)⟩
  obtain ⟨S,_,hs⟩ := I.exists_max_image (fun S => (f S).card) hi
  have key : Ω.card ≤ m + 2^Fintype.card ι * (f S).card := by
    refine count_cover (I:=I) (f:=f) ?_ hbad (by simp [I]) hs
    intro t ht hn
    have hw : Split a b U δ η (x t) :=
      Classical.byContradiction fun h => hn (mem_filter.mpr ⟨ht,h⟩)
    obtain ⟨R,hr⟩ := hw
    exact ⟨R,mem_powerset.mpr (subset_univ _),mem_filter.mpr ⟨ht,hr⟩⟩
  have hn : (f S).Nonempty := by
    by_contra hh
    rw [not_nonempty_iff_eq_empty.mp hh,card_empty,mul_zero,add_zero] at key
    exact not_le_of_gt hgood key
  obtain ⟨t,ht⟩ := hn
  exact ⟨S,(mem_filter.mp ht).2.1,key⟩

end ClockProjections
