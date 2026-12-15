import RealOverlap.Geometric
import PadicOverlap.EntropyBound

/-! A finite entropy bound for repeated entries from a common list. -/
noncomputable section
namespace RealOverlap
open Finset
open scoped Classical
open PadicOverlap PadicOverlap.Law

variable {Ω τ Y : Type*} [Fintype Ω] [Fintype τ] [DecidableEq τ] (ν : Law Ω)

lemma count_cost {m : ℝ} (hm : 0 < m) (N : ℕ) (u : Ω → τ → ℕ)
    (budget : ∀ x, ∑ t, u x t ≤ N) :
    ν.H u ≤ (Fintype.card τ : ℝ) * Real.log (m+1) + (N : ℝ)/m := by
  let tag (x : Ω) (t : τ) : Fin (N+1) :=
    ⟨u x t,Nat.lt_succ_of_le ((single_le_sum (f := u x)
       (fun _ _ => Nat.zero_le _) (mem_univ t)).trans (budget x))⟩
  let trivialKey (_ : Ω) := ()
  have hc : ν.H trivialKey = 0 := by
    have h (x : Ω) : cell trivialKey x = univ := by ext; simp [trivialKey]
    simp [H,h]
  have ht : ν.H u ≤ ν.H (finer trivialKey tag) := by
    refine ν.H_mono _ _ fun x y h => ?_
    have he := congrArg Prod.snd h
    exact funext fun t => congrArg Fin.val (congrFun he t)
  have he := forecast ν trivialKey tag (fun _ v => wordWeight m v)
    (fun _ _ => (wordWeight_pos hm _).le) (fun _ => wordWeight_sum hm)
    (fun _ _ => wordWeight_pos hm _)
  rw [hc,sub_zero] at he
  let C := (Fintype.card τ : ℝ) * Real.log (m+1) + (N : ℝ)/m
  refine ht.trans (he.trans ?_)
  calc
    _ ≤ ∑ x, ν.p x * C := by
      refine sum_le_sum fun x _ => mul_le_mul_of_nonneg_left
        ((wordWeight_cost hm (tag x)).trans (add_le_add le_rfl
          (div_le_div_of_nonneg_right ?_ hm.le))) (ν.nn x)
      change ∑ t, (u x t : ℝ) ≤ ↑N
      exact_mod_cast budget x
    _ = _ := by rw [← sum_mul, ν.total, one_mul]

/-- Entries can repeat arbitrarily often: it is enough to bound the
total multiplicity in each individual description. -/
theorem mass_dictionary {ι : Type*} [Fintype ι] [Nonempty ι] [AddCommMonoid Y]
    (f : Ω → ι → Y) (v : τ → Y) (u : Ω → ι → τ → ℕ) (L : ℕ)
    (decode : ∀ x i, f x i = ∑ t, u x i t • v t)
    (budget : ∀ x i, ∑ t, u x i t ≤ L) :
    ν.H (fun x => ∑ i, f x i) ≤
       (Fintype.card τ : ℝ) * Real.log (Fintype.card ι + 1) + L := by
  let counts (x : Ω) (t : τ) := ∑ i, u x i t
  have hn (x) : ∑ t, counts x t ≤ Fintype.card ι * L := by
    unfold counts
    rw [sum_comm]
    exact (sum_le_sum (fun i _ => budget x i)).trans (by simp)
  have hr (x) : ∑ i, f x i = ∑ t, counts x t • v t := by
    simp only [decode, counts, sum_smul]
    exact sum_comm
  have h := (ν.H_mono (fun x => ∑ i, f x i) counts (by
    intro x y he
    dsimp only
    rw [hr,hr,he])).trans (count_cost ν (show (0 : ℝ) < Fintype.card ι by positivity)
      (Fintype.card ι * L) counts hn)
  have hi : (Fintype.card ι : ℝ) ≠ 0 := by positivity
  simpa only [Nat.cast_mul, mul_div_cancel_left₀ _ hi] using h

end RealOverlap
