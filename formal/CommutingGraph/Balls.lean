import CommutingGraph.Probability

/-! Balls defined by conjugacy-class size. Small conjugacy classes have positive density. -/
noncomputable section
namespace CommutingGraph
open Subgroup Finset
open scoped Classical BigOperators

variable {H : Type*} [Group H]

open scoped commutatorElement
variable [Fintype H]

def ball (H : Type*) [Group H] [Fintype H] (r : ℕ) :=
  Finset.univ.filter (fun x : H => (centralizer {x}).index ≤ r)

variable {r s b : ℕ} {x y : H}

@[simp] lemma ball_mem : x ∈ ball H r ↔ (centralizer {x}).index ≤ r := by simp [ball]

lemma ball_mono (h : r ≤ s) : ball H r ⊆ ball H s :=
  fun _ hx => ball_mem.mpr ((ball_mem.mp hx).trans h)

lemma ball_mul (hx : x ∈ ball H r) (hy : y ∈ ball H s) : x*y ∈ ball H (r*s) := by
  have hc : centralizer {x} ⊓ centralizer {y} ≤ centralizer {x*y} := by
    intro z hz
    exact mem_centralizer_singleton_iff.mpr (Commute.mul_right
      (mem_centralizer_singleton_iff.mp hz.1) (mem_centralizer_singleton_iff.mp hz.2)).eq
  exact ball_mem.mpr ((idx_mono hc).trans (index_inf_le.trans
    (Nat.mul_le_mul (ball_mem.mp hx) (ball_mem.mp hy))))

lemma ball_inv (hx : x ∈ ball H r) : x⁻¹ ∈ ball H r := by
  have hc : centralizer {x} ≤ centralizer {x⁻¹} :=
    fun _ h => mem_centralizer_singleton_iff.mpr
      (Commute.inv_right (mem_centralizer_singleton_iff.mp h)).eq
  exact ball_mem.mpr ((idx_mono hc).trans (ball_mem.mp hx))

lemma ball_one (hr : 0 < r) : (1:H) ∈ ball H r := by
  have hc : centralizer ({1} : Set H) = ⊤ := by ext; simp [mem_centralizer_singleton_iff]
  rw [ball_mem,hc,index_top];exact hr

lemma chance_cap (x : H) (r : ℕ) :
    chance x * r ≤ 1 + if x ∈ ball H r then (r:ℝ) else 0 := by
  split
  · linarith [mul_le_mul_of_nonneg_right (chance_le x) (Nat.cast_nonneg (α:=ℝ) r)]
  next h =>
    rw [add_zero,←chance_mul x]
    exact mul_le_mul_of_nonneg_left (Nat.cast_le.mpr
      (le_of_not_ge (mt ball_mem.mpr h))) (chance_pos x).le

lemma many (hb : 0 < b) (hc : (b:ℝ)⁻¹ ≤ commProb H) :
    Fintype.card H ≤ (ball H (2*b)).card * (2*b) := by
  have hu := Finset.sum_le_sum (s:=Finset.univ) fun x _ => chance_cap (x:H) (2*b)
  rw [Finset.sum_add_distrib,←Finset.sum_mul,Finset.sum_const,←Finset.sum_filter,
    Finset.sum_const,nsmul_eq_mul,nsmul_eq_mul,mul_one,Finset.card_univ] at hu
  have he : Finset.univ.filter (fun x => x ∈ ball H (2*b)) = ball H (2*b) := by ext;simp
  rw [he] at hu
  rw [←chance_cp,Fintype.expect_eq_sum_div_card,le_div_iff₀ (Nat.cast_pos.mpr Fintype.card_pos),
    inv_mul_le_iff₀ (Nat.cast_pos.mpr hb)] at hc
  norm_cast at hu
  have hd : (Fintype.card H:ℝ) ≤ (ball H (2*b)).card * ((2*b:ℕ):ℝ) := by
    push_cast at hu ⊢
    linarith
  exact_mod_cast hd

end CommutingGraph
