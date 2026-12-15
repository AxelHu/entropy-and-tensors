import DiagonalDimension.Ladder

/-! Read the exact sum once, then a low-cost path of partitions of the summands. -/
noncomputable section
namespace DiagonalDimension
open Finset
open scoped Classical
open PadicOverlap PadicOverlap.Law
open DiagonalOverlap

variable {I Ω K : Type*} [Fintype I] [Fintype Ω]

namespace Ladder
variable (L : Ladder Ω I) (μ : Law Ω)

variable (Y : Ω → I → ℝ) (M m : ℕ)

def Scales := ∀ j x y i, |L.val (j+1) x i - L.val (j+1) y i| ≤
    (M:ℝ)*|L.val j x i - L.val j y i|

def Reads := ∀ j x y, familySum (Fin m) Y x = familySum (Fin m) Y y →
    familySum (Fin m) (L.val j) x = familySum (Fin m) (L.val j) y

def Ends (n : ℕ) := ∀ x y, (∀ i, |L.val n x i - L.val n y i| ≤ 1) → Y x = Y y

lemma coding_path (hs : L.Scales M) (hr : L.Reads Y m) :
    ∃ k : ℕ → Ω → Ω, (∀ j, Fits (L.val j) (k j)) ∧
      (k 0 = representative (tags (L.val 0))) ∧ ∀ j,
      bill μ Y m (k (j+1)) ≤ bill μ Y m (k j) + unitCost m M * lengths μ (k j) (L.val j) := by
  let T (j : ℕ) := {k : Ω → Ω // Fits (L.val j) k}
  let k₀ : T 0 := ⟨representative (tags (L.val 0)),fun x y e i =>
    same_cell (congrFun ((representative_eq _ _ _).mp e) i)⟩
  have step (j : ℕ) (k : T j) := refine_cells μ (L.val j) k.1 M Y (L.val (j+1)) m
    k.2 (hs j) (hr j)
  let next (j : ℕ) (k : T j) : T (j+1) :=
    ⟨(step j k).choose,(step j k).choose_spec.1⟩
  let path : ∀ j, T j := Nat.rec (motive:=T) k₀ next
  exact ⟨fun j => (path j).1,fun j => (path j).2,rfl,fun j =>
    (step j (path j)).choose_spec.2⟩

lemma codes_cost (k : ℕ → Ω → Ω)
    (h : ∀ j, bill μ Y m (k (j+1)) ≤
       bill μ Y m (k j) + unitCost m M * lengths μ (k j) (L.val j)) (n : ℕ) :
    bill μ Y m (k n) ≤ bill μ Y m (k 0) +
      unitCost m M * ∑ j ∈ range n, lengths μ (k j) (L.val j) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ,mul_add,←add_assoc]
    exact (h n).trans (add_le_add_left ih _)

theorem lower (n a : ℕ) (hs : L.Scales M) (hr : L.Reads Y m) (he : L.Ends Y n) :
    (m:ℝ)*μ.H Y ≤
      (m:ℝ)*μ.H (tags (L.val 0)) + (words μ m).H (familySum (Fin m) Y) +
      unitCost m M * ((Fintype.card I:ℝ) * (AffineOverlap.budget a * AffineOverlap.rate μ) +
        2^a * L.weight μ n) := by
  obtain ⟨k,hk,h0,h⟩ := L.coding_path μ Y M m hs hr
  have hp : bill μ Y m (k 0) ≤
      (m:ℝ)*μ.H (tags (L.val 0)) + (words μ m).H (familySum (Fin m) Y) := by
    refine (H_pair_le _ _ _).trans_eq ?_
    rw [replica_entropy,Fintype.card_fin,h0]
    rw [μ.H_congr (representative_eq (tags (L.val 0)))]
  have hf : (m:ℝ)*μ.H Y ≤ bill μ Y m (k n) := by
    have hh := replica_entropy (Fin m) μ Y
    rw [Fintype.card_fin] at hh
    rw [←hh]
    exact (words μ m).H_mono _ _ fun x y e => funext fun i =>
      he _ _ (hk n (x i) (y i) (congrFun (Prod.mk.inj e).1 i))
  exact hf.trans ((L.codes_cost μ Y M m k h n).trans
    (add_le_add hp (mul_le_mul_of_nonneg_left (L.trade μ k hk a n) (unitCost_nn _ _))))

end Ladder

end DiagonalDimension
