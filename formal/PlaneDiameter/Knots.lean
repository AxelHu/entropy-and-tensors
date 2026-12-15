import PlaneDiameter.Shape

/-! Endpoints of finitely many uniform subdivisions suffice, including a duplicated endpoint on a collapsed arc. -/
noncomputable section
open Finset Set Complex
open scoped Real
namespace PlaneDiameter
set_option maxHeartbeats 1800000
variable {ι κ τ : Type} [Fintype ι] [Fintype κ] [Fintype τ]

def Marks (G : Set ℂ) (s : ℝ) (c z : ℂ) (a w : ℝ) :=
  ∃ m : ℕ, 0 < m ∧ 0 ≤ w ∧ w ≤ (m:ℝ)*s ∧
    ∀ i : ℕ, i ≤ m → c+turn (a+(i:ℝ)*(w/m))*z ∈ G

lemma grid_pair {m : ℕ} (hm : 0 < m) {t : ℝ} (ht : t∈Icc (0:ℝ) 1) :
    ∃ i : ℕ, i+1 ≤ m ∧ (i:ℝ) ≤ m*t ∧ m*t ≤ (i:ℝ)+1 := by
  have hp : (0:ℝ)<m := by exact_mod_cast hm
  rcases ht.2.eq_or_lt with h|h
  · refine ⟨m-1,by omega,?_,?_⟩ <;> rw [Nat.cast_sub hm,h] <;> norm_num
  let k := ⌊(m:ℝ)*t⌋₊
  have hk : (k:ℝ) ≤ m*t := Nat.floor_le (mul_nonneg hp.le ht.1)
  refine ⟨k,?_, hk,(Nat.lt_floor_add_one _).le⟩
  have h₁ : (k:ℝ) < m := by linarith [mul_lt_mul_of_pos_left h hp]
  exact Nat.succ_le_of_lt (by exact_mod_cast h₁)

lemma from_marks {G : Set ℂ} {s a w : ℝ} {c z : ℂ} (hs : 0 < s)
    (hz : ‖z‖ ≤ 1) (hg : Marks G s c z a w) {t : ℝ} (ht : t∈Icc (0:ℝ) 1) :
    ∃ (l r v : ℝ) (b u : ℂ), ‖u‖ ≤ 1 ∧ b+turn l*u ∈ G ∧ b+turn r*u ∈ G ∧
      l<r ∧ r-l≤s ∧ v∈Icc l r ∧ c+turn (a+t*w)*z=b+turn v*u := by
  obtain ⟨m,hm,h₀,h₁,hg⟩ := hg
  rcases h₀.eq_or_lt with he|he
  · subst w
    have hh := hg 0 (Nat.zero_le _)
    simp only [Nat.cast_zero,zero_mul,add_zero] at hh
    refine ⟨0,s,0,c+turn a*z,0,by simp,by simpa using hh,by simpa using hh,hs,
      by simp,⟨le_rfl,hs.le⟩,by simp⟩
  have hp : 0 < (m:ℝ) := by exact_mod_cast hm
  have hw : 0 < w/m := by positivity
  have h₂ : w/m ≤ s := (div_le_iff₀ hp).mpr (by linarith)
  obtain ⟨i,hi,hl,hu⟩ := grid_pair hm ht
  refine ⟨a+(i:ℝ)*(w/m),a+((i+1:ℕ):ℝ)*(w/m),a+t*w,c,z,hz,
    hg i (by omega),hg (i+1) hi,?_,?_,⟨?_,?_⟩,rfl⟩
  · push_cast
    linarith
  · push_cast
    linarith
  · have hd := mul_le_mul_of_nonneg_right hl hw.le
    rw [show (m:ℝ)*t*(w/m)=t*w by field_simp] at hd
    linarith
  · have hd := mul_le_mul_of_nonneg_right hu hw.le
    rw [show (m:ℝ)*t*(w/m)=t*w by field_simp] at hd
    push_cast
    linarith
