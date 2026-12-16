import Pruning.Mass

/-! A marked bound interpolates against total mass. Exponents multiply under composition. -/
open Finset
namespace Pruning
set_option maxHeartbeats 1200000

variable {X : Type} [Fintype X]

theorem young_pair {a b A B u v z : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hu : b ≤ 1)
    (hA : 0 ≤ A) (hB : 0 ≤ B) (hx : 0 ≤ u) (hy : 0 ≤ v) (hz : 0 ≤ z) :
    A^(1-b) * B^b * (a * (z * (u^(1-b) * v^b))) ≤
      (1-b)*A * (a*(z*u)) + b*B * (a*(z*v)) := by
  have e := Real.geom_mean_le_arith_mean2_weighted (sub_nonneg.mpr hu)
    hb (mul_nonneg hA hx) (mul_nonneg hB hy) (by ring)
  rw [Real.mul_rpow hA hx,Real.mul_rpow hB hy] at e
  refine le_trans (le_of_eq ?_) (le_trans (mul_le_mul_of_nonneg_left e (mul_nonneg ha hz))
    (le_of_eq ?_)) <;> ring

theorem power_product {T x : ℝ} (ht : 0 < T) (hx : 0 < x) (a b : ℝ) :
    (T^(1-a)*x^a)^(1-b) * T^b * (T^(1-a*b)*x^(a*b)) =
      T * (T^(1-a)*x^a) := by
  rw [Real.mul_rpow (Real.rpow_nonneg ht.le _) (Real.rpow_nonneg hx.le _),
    ← Real.rpow_mul ht.le,← Real.rpow_mul hx.le]
  calc
    _ = T^((1-a)*(1-b)+b+(1-a*b)) * x^(a*(1-b)+a*b) := by
      rw [Real.rpow_add ht,Real.rpow_add ht,Real.rpow_add hx]
      ring
    _ = _ := by
      rw [show (1-a)*(1-b)+b+(1-a*b) = 1+(1-a) by ring,show a*(1-b)+a*b=a by ring,
        Real.rpow_add ht,Real.rpow_one]
      ring

omit [Fintype X] in
theorem mass_zero {μ ν : X → ℝ} (hp : ∀ x, 0 ≤ μ x) (h : Good μ ν)
    {s : Finset X} (e : mass μ s = 0) : mass ν s = 0 := by
  apply sum_eq_zero
  intro x hx
  apply (h x).2
  exact le_antisymm ((single_le_sum (f:=μ) (fun y _ => hp y) hx).trans_eq e) (hp x)

theorem interpolate {μ : X → ℝ} {L : Mix (X → ℝ)} {a b : ℝ}
    (hp : ∀ x, 0 ≤ μ x) (ha : 0 < a) (hb : 0 < b) (hu : b ≤ 1)
    (h : Kernel a μ L) (x : X) (s : Finset X) :
    a * L.avg (fun ν => ν x * (mass ν univ ^ (1-b) * mass ν s ^ b))
      ≤ μ x * (mass μ univ ^ (1-a*b) * mass μ s ^ (a*b)) := by
  rcases (mass_pos hp s).eq_or_lt with he|hs
  · rw [← he, Real.zero_rpow (mul_pos ha hb).ne',mul_zero,mul_zero]
    rw [Mix.cong (g:=fun _ => 0) h.good (fun ν hn => by
      rw [mass_zero hp hn he.symm,Real.zero_rpow hb.ne',mul_zero,mul_zero])]
    simp [Mix.const]
  let T := mass μ univ
  let A := T^(1-a)*mass μ s^a
  have ht : 0 < T := hs.trans_le (mass_le hp s)
  have hA : 0 < A := mul_pos (Real.rpow_pos_of_pos ht _) (Real.rpow_pos_of_pos hs _)
  have hv := h.pair x univ
  rw [mass_power ht.le] at hv
  have hw := h.pair x s
  apply le_of_mul_le_mul_left _ (mul_pos (Real.rpow_pos_of_pos hA (1-b))
    (Real.rpow_pos_of_pos ht b))
  let f := fun (ν : X → ℝ) => ν x * (mass ν univ^(1-b) * mass ν s^b)
  let g := fun (ν : X → ℝ) => ν x * mass ν univ
  let j := fun (ν : X → ℝ) => ν x * mass ν s
  have hc := Mix.lower (f:=fun ν => A^(1-b)*T^b * (a*f ν))
    (g:=fun ν => (1-b)*A * (a*g ν) + b*T * (a*j ν)) h.good
    (fun ν hn => young_pair ha.le hb.le hu hA.le ht.le (mass_pos (fun y => (hn y).1) univ)
      (mass_pos (fun y => (hn y).1) s) (hn x).1)
  rw [Mix.left,Mix.left,Mix.add,Mix.left,Mix.left,Mix.left,Mix.left] at hc
  refine hc.trans ((add_le_add
    (mul_le_mul_of_nonneg_left hv (mul_nonneg (sub_nonneg.mpr hu) hA.le))
    (mul_le_mul_of_nonneg_left hw (mul_nonneg hb.le ht.le))).trans (le_of_eq ?_))
  change (1-b)*A*(μ x*T) + b*T*(μ x*A) = A^(1-b)*T^b*(μ x*(T^(1-a*b)*mass μ s^(a*b)))
  rw [mul_left_comm (A^(1-b)*T^b) (μ x)]
  unfold A
  rw [power_product ht hs a b]
  ring

end Pruning
