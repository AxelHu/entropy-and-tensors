import Mathlib.Topology.MetricSpace.HausdorffDistance
import Mathlib.Topology.Order.Compact
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.Algebra.InfiniteSum.Real

/-! Two interlaced sequences of exceptional digits. -/
open Finset
namespace SparseMarkers
set_option maxHeartbeats 1200000

noncomputable section

def k : ℕ → ℕ
  | 0 => 10
  | j+1 => 6*k j+6

def h (j : ℕ) : ℕ := 2*k j - 1
def Mark (l : ℕ) : Prop := ∃ j, l=k j ∨ (j≠0 ∧ l=h j)

lemma k0 : k 0 = 10 := rfl
lemma ks (j : ℕ) : k (j+1) = 6*k j+6 := rfl
lemma kmin (j : ℕ) : 10+j ≤ k j := by
  induction j with
  | zero => simp [k]
  | succ j ih => rw [ks]; omega

lemma km : StrictMono k := strictMono_nat_of_lt_succ fun i => by rw [ks]; omega
lemma kh (j : ℕ) : k j < h j := by have := kmin j; unfold h; omega
lemma hk (j : ℕ) : h j < k (j+1) := by unfold h; rw [ks]; omega

lemma mk (j : ℕ) : Mark (k j) := ⟨j,Or.inl rfl⟩
lemma mh (j : ℕ) : Mark (h (j+1)) := ⟨_,Or.inr ⟨Nat.succ_ne_zero _,rfl⟩⟩

lemma mark_min {l : ℕ} (hl : Mark l) : 10 ≤ l := by
  obtain ⟨i,h1|⟨_,h1⟩⟩ := hl <;> have := kmin i
  · omega
  · have := kh i; omega

lemma mark_zones {l : ℕ} (hl : Mark l) (j : ℕ) :
    l ≤ h j ∨ k (j+1) ≤ l := by
  obtain ⟨i,h1⟩ := hl
  by_cases ij : i ≤ j
  · left
    have := km.monotone ij
    unfold h at *
    omega
  · right
    have : k (j+1) ≤ k i := km.monotone (Nat.not_le.mp ij)
    have := kh i
    omega

lemma mark_same {l j : ℕ} (hl : Mark l) (hu : k j ≤ l) (hv : l ≤ h j) :
    l = k j ∨ (j≠0 ∧ l=h j) := by
  obtain ⟨i,h1⟩ := hl
  rcases lt_trichotomy i j with hi|hi|hi
  · have : k (i+1) ≤ k j := km.monotone hi
    have := hk i
    have := kh i
    omega
  · exact hi ▸ h1
  · have : k (j+1) ≤ k i := km.monotone hi
    have := hk j
    have := kh i
    omega

lemma mark_start {l : ℕ} (hl : Mark l) : l=10 ∨ 66 ≤ l := by
  rcases mark_zones hl 0 with h1|h1
  · have h2 := mark_same hl (j:=0) (mark_min hl) h1
    simp [k] at h2
    exact Or.inl h2
  · exact Or.inr h1

def r : ℝ := 1/1024
lemma rp : 0 < r := by norm_num [r]
lemma rl : r < 1 := by norm_num [r]
lemma pw (n : ℕ) : 0 < r^n := pow_pos rp n
lemma pu (n : ℕ) : r^n ≤ 1 := pow_le_one₀ rp.le rl.le
lemma pm {m n : ℕ} (h : m ≤ n) : r^n ≤ r^m :=
  pow_le_pow_of_le_one rp.le rl.le h

open scoped Classical in
def bit (l : ℕ) : ℝ := if Mark l then 1 else 0

lemma bit_zero {l : ℕ} (h : ¬Mark l) : bit l = 0 := if_neg h
lemma bit_one {l : ℕ} (h : Mark l) : bit l = 1 := if_pos h

lemma binary (l : ℕ) : bit l = 0 ∨ bit l = 1 := by
  by_cases h : Mark l
  · exact Or.inr (bit_one h)
  · exact Or.inl (bit_zero h)

def deficit (l : ℕ) : ℝ := (1-r)*∑' n : ℕ, r^n * bit (l+n)
def ξ (l : ℕ) : ℝ := 1-deficit l

lemma coeff (l n : ℕ) : 0 ≤ r^n * bit (l+n) ∧ r^n * bit (l+n) ≤ r^n := by
  rcases binary (l+n) with h|h <;> rw [h] <;> simp [(pw n).le]

lemma seri (l : ℕ) : Summable fun n : ℕ => r^n * bit (l+n) :=
  Summable.of_nonneg_of_le (fun n => (coeff l n).1) (fun n => (coeff l n).2)
    (summable_geometric_of_lt_one rp.le rl)

lemma deficit_bounds (l : ℕ) : 0 ≤ deficit l ∧ deficit l ≤ 1 := by
  have hs := (seri l).tsum_le_tsum (fun n => (coeff l n).2)
    (summable_geometric_of_lt_one rp.le rl)
  have hr : 0 < 1-r := sub_pos.mpr rl
  rw [tsum_geometric_of_lt_one rp.le rl] at hs
  refine ⟨mul_nonneg hr.le (tsum_nonneg fun n => (coeff l n).1),?_⟩
  exact (mul_le_mul_of_nonneg_left hs hr.le).trans (by rw [mul_inv_cancel₀ hr.ne'])

lemma xib (l : ℕ) : 0 ≤ ξ l ∧ ξ l ≤ 1 := by
  unfold ξ; constructor <;> linarith [deficit_bounds l]

lemma deficit_rec (l : ℕ) :
    deficit l = (1-r)*bit l + r*deficit (l+1) := by
  unfold deficit
  rw [(seri l).tsum_eq_zero_add]
  have he : (fun n : ℕ => r^(n+1)*bit (l+(n+1))) =
      (fun n : ℕ => r*(r^n*bit (l+1+n))) := by
    funext n; rw [show l+(n+1) = l+1+n by omega,pow_succ]; ring
  rw [he,tsum_mul_left]
  simp only [Nat.add_zero,pow_zero]
  ring

lemma xi_rec (l : ℕ) :
    ξ l = r*ξ (l+1)+(1-r)*(1-bit l) := by
  unfold ξ; rw [deficit_rec l]; ring

lemma gap_aux (a m : ℕ) (hz : ∀ u, a ≤ u → u < a+m → ¬Mark u) :
    deficit a = r^m*deficit (a+m) := by
  induction m generalizing a with
  | zero => simp
  | succ m ih =>
    rw [deficit_rec a,bit_zero (hz a le_rfl (by omega)),ih (a+1) (by
      intro u hu h; exact hz u (by omega) (by omega))]
    rw [show a+1+m = a+(m+1) by omega,pow_succ]
    ring
end

end SparseMarkers
