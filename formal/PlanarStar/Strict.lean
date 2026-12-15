import PlanarStar.Projector

/-! Removing the tiny positive slack in the comparison Gram matrix
leaves a strictly positive definite kernel on distinct points.
Hadamard powers of 1 - chord/2 isolate the diagonal. -/

open Real Finset Filter Topology
open StarRatio (Schur)
noncomputable section
namespace PlanarStar
set_option maxHeartbeats 1150000

variable {ι : Type} [Fintype ι]
def raised (n : ℕ) (u v : ℝ) := base u v ^ n

lemma raise_step (x a : ι → ℝ) (n : ℕ) :
    gram (raised (n+2)) x a ≤ 2*gram (raised (n+1)) x a := by
  have he : (fun u v => 2*raised (n+1) u v+(-1)*raised (n+2) u v) =
      fun u v => (1/2*(1+cos (u-v))) * base u v^n := by
    ext u v
    have hb : 2*base u v - base u v^2 = 1/2*(1+cos (u-v)) := by
      unfold base
      linarith [chord_sq u v]
    rw [← hb]
    unfold raised
    ring
  have hp := gram_linear (raised (n+1)) (raised (n+2)) 2 (-1) x a
  rw [he] at hp
  have hn := (((Schur.one.add (schur_cos x)).scale
    (by norm_num : (0:ℝ) ≤ 1/2)).mul ((schur_base x).pow n)).positive a
  unfold gram at hp ⊢
  linarith

lemma base_lim (x a : ι → ℝ) (hx : ∀ i j, i ≠ j → 0 < chord (x i) (x j)) :
    Tendsto (fun n => gram (raised n) x a) atTop (𝓝 (∑ i, a i^2)) := by
  classical
  have h (i j : ι) : Tendsto (fun n => a i*a j*raised n (x i) (x j)) atTop
      (𝓝 (if j = i then a i^2 else 0)) := by
    by_cases he : j = i
    · subst j; simp [raised,base,sq]
    have h₁ : 0 ≤ base (x i) (x j) := by
      unfold base; linarith [(chord_bounds (x i) (x j)).2]
    have h₂ : base (x i) (x j) < 1 := by unfold base; linarith [hx i j (Ne.symm he)]
    simpa only [if_neg he,mul_zero,raised] using
      (tendsto_pow_atTop_nhds_zero_of_lt_one h₁ h₂).const_mul (a i*a j)
  simpa [gram] using tendsto_finset_sum univ fun i _ => tendsto_finset_sum univ fun j _ => h i j

lemma base_strict (x a : ι → ℝ) (hx : ∀ i j, i ≠ j → 0 < chord (x i) (x j))
    (ha : a ≠ 0) : 0 < gram base x a := by
  by_contra! hn
  have hz : ∀ n : ℕ, gram (raised (n+1)) x a ≤ 0 := by
    intro n
    induction n with
    | zero =>
      have he : raised 1 = base := by ext; simp [raised]
      simpa only [he] using hn
    | succ n ih => exact (raise_step x a n).trans (by linarith)
  have hu : (∑ i, a i^2) ≤ 0 := by
    apply le_of_tendsto (base_lim x a hx)
    filter_upwards [eventually_ge_atTop 1] with n h
    obtain ⟨m,hm⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
    exact hm.symm ▸ hz m
  apply ha
  ext i
  have hlo := single_le_sum (f:=fun j => a j^2) (fun _ _ => sq_nonneg _) (mem_univ i)
  simp only [Pi.zero_apply]
  nlinarith

end PlanarStar
