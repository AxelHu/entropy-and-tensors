import SecretForcing.Step
import Mathlib.GroupTheory.Index
import Mathlib.Analysis.SpecialFunctions.Log.Base

/-! # Index polymatroids and the prime-secret dichotomy -/
namespace SecretForcing.Coset
open Subgroup
noncomputable section

variable {α G : Type*} [Group G] (N : α → Subgroup G) (A B : Set α)

def ker (A : Set α) : Subgroup G := ⨅ i ∈ A, N i

lemma mem {x : G} : x ∈ ker N A ↔ ∀ i ∈ A, x ∈ N i := by
  simp [ker, mem_iInf]

@[simp] lemma single (i : α) : ker N {i} = N i := by simp [ker]
@[simp] lemma none : ker N ∅ = ⊤ := by simp [ker]

lemma join : ker N (A ∪ B) = ker N A ⊓ ker N B := by
  ext x
  simp only [mem,mem_inf,Set.mem_union]
  grind

lemma rev {A B : Set α} (h : A ⊆ B) : ker N B ≤ ker N A := by
  intro x hx
  exact (mem _ _).mpr fun i hi => (mem _ _).mp hx i (h hi)

variable [Finite G]

lemma ipos (K : Subgroup G) : 0 < K.index := by
  rw [index_eq_card]
  exact Nat.card_pos

lemma rpos (K L : Subgroup G) : 0 < K.relIndex L := ipos _

omit [Finite G] in
lemma product (K L : Subgroup G) : K.relIndex L * L.index = (K ⊓ L).index := by
  have h := relIndex_mul_index (show K ⊓ L ≤ L from inf_le_right)
  rwa [inf_relIndex_right] at h

variable {b : ℝ}

lemma diff (b : ℝ) :
    Real.logb b (ker N (A ∪ B)).index - Real.logb b (ker N B).index =
      Real.logb b ((ker N A).relIndex (ker N B)) := by
  have hx : 0 < ((ker N A).relIndex (ker N B) : ℝ) := by
    exact_mod_cast rpos _ _
  have hy : 0 < ((ker N B).index : ℝ) := by exact_mod_cast ipos _
  rw [join, ← product, Nat.cast_mul, Real.logb_mul hx.ne' hy.ne',add_sub_cancel_right]

def rank (hb : 1 < b) : Rank α where
  h A := Real.logb b (ker N A).index
  empty := by simp
  mono := by
    intro A B h
    exact Real.logb_le_logb_of_le hb (by exact_mod_cast ipos _)
      (by exact_mod_cast Nat.le_of_dvd (ipos _) (index_dvd_of_le (rev N h)))
  submod A B := by
    have hle : ker N B ≤ ker N (A ∩ B) := rev N Set.inter_subset_right
    have hx := relIndex_le_of_le_right (H := ker N A) hle (rpos _ _).ne'
    have h := Real.logb_le_logb_of_le hb
      (show 0 < ((ker N A).relIndex (ker N B) : ℝ) by exact_mod_cast rpos _ _)
      (show ((ker N A).relIndex (ker N B) : ℝ) ≤
        (ker N A).relIndex (ker N (A ∩ B)) by exact_mod_cast hx)
    rw [← diff N A B b, ← diff N A (A ∩ B) b,
        show A ∪ (A ∩ B) = A by tauto_set] at h
    linarith

lemma read (hb : 1 < b) : (rank N hb).c A B =
    Real.logb b ((ker N A).relIndex (ker N B)) := diff _ _ _ _

variable {p : ℕ}

open scoped Classical in
lemma conditional (hp : p.Prime) (d : α) (hn : (N d).Normal)
    (hi : (N d).index = p) :
    ((rank N (show (1:ℝ) < p by exact_mod_cast hp.one_lt)).c {d} A) =
      if ker N A ≤ N d then 0 else 1 := by
  classical
  rw [read,single]
  split_ifs with h
  · rw [relIndex_eq_one.mpr h,Nat.cast_one,Real.logb_one]
  · have u := relIndex_dvd_index_of_normal (N d) (ker N A)
    rw [hi] at u
    rw [(Nat.dvd_prime hp).mp u |>.resolve_left (mt relIndex_eq_one.mp h),
      Real.logb_self_eq_one (by exact_mod_cast hp.one_lt)]

end
end SecretForcing.Coset
