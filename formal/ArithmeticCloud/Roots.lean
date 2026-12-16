import Mathlib.NumberTheory.Divisors
import Mathlib.Data.Int.ModEq
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-! Counting modular square roots with one gcd tag, without a prime-by-prime analysis. -/
open Finset
namespace ArithmeticCloud
set_option maxHeartbeats 1200000


namespace Binary

theorem both {g k t : ℤ} (hg : g ∣ t) (hk : k ∣ t) :
    g*k ∣ (Int.gcd g k : ℤ)*t := by
  rw [Int.gcd_eq_gcd_ab]
  obtain ⟨r,hr⟩ := hg
  obtain ⟨s,hs⟩ := hk
  refine ⟨g.gcdA k * s + g.gcdB k * r, ?_⟩
  calc
    _ = g * g.gcdA k * (k*s) + k * g.gcdB k * (g*r) := by rw [← hr,← hs]; ring
    _ = _ := by ring

/-- Fix one root t. Every root x satisfies x ≡ t mod g and x ≡ -t mod b/g. -/
theorem complementary {b D t x : ℤ} (hb : b ≠ 0)
    (ht : b ∣ t^2+D) (hx : b ∣ x^2+D) :
    let g : ℤ := Int.gcd b (x-t)
    b/g ∣ x+t := by
  let g : ℤ := Int.gcd b (x-t)
  have hg : g ∣ b := Int.gcd_dvd_left _ _
  have hne : g ≠ 0 := ne_zero_of_dvd_ne_zero hb hg
  have prod : b ∣ (x-t)*(x+t) := by
    rw [show (x-t)*(x+t) = x^2+D-(t^2+D) by ring]
    exact dvd_sub hx ht
  obtain ⟨w,hw⟩ := prod
  have h : b ∣ g*(x+t) := by
    unfold g
    rw [Int.gcd_eq_gcd_ab]
    refine ⟨b.gcdA (x-t)*(x+t) + w*b.gcdB (x-t), ?_⟩
    rw [mul_add b, ← mul_assoc b w, ← hw]
    ring
  obtain ⟨v,hv⟩ := h
  dsimp only
  refine ⟨v, mul_left_cancel₀ hne ?_⟩
  change g*(x+t) = g*(b/g*v)
  rw [hv, ← mul_assoc, mul_comm g, Int.ediv_mul_cancel hg]

theorem root_diff {b D t x y : ℤ} (hb : b ≠ 0)
    (ht : b ∣ t^2+D) (hx : b ∣ x^2+D) (hy : b ∣ y^2+D)
    (hxy : Int.gcd b (x-t) = Int.gcd b (y-t)) :
    b ∣ 2*D*(x-y) := by
  let g : ℤ := Int.gcd b (x-t)
  let k := b/g
  have hg : g ∣ b := Int.gcd_dvd_left _ _
  have hgy : g ∣ y-t := by unfold g; rw [hxy]; exact Int.gcd_dvd_right _ _
  have hgx : g ∣ x-t := Int.gcd_dvd_right _ _
  have hkx : k ∣ x+t := complementary hb ht hx
  have hky : k ∣ y+t := by unfold k g; rw [hxy]; exact complementary hb ht hy
  have hgxy : g ∣ x-y := by
    simpa using dvd_sub hgx hgy
  have hkxy : k ∣ x-y := by
    simpa using dvd_sub hkx hky
  let e : ℤ := Int.gcd g k
  have eg : e ∣ g := Int.gcd_dvd_left _ _
  have ek : e ∣ k := Int.gcd_dvd_right _ _
  have h2 : e ∣ 2*t := by
    rw [show 2*t = x+t-(x-t) by ring]
    exact dvd_sub (ek.trans hkx) (eg.trans hgx)
  have hD : e ∣ 2*D := by
    rw [show 2*D = 2*(t^2+D)-2*t*t by ring]
    exact dvd_sub (dvd_mul_of_dvd_right (eg.trans (hg.trans ht)) _) (dvd_mul_of_dvd_left h2 _)
  have h := both hgxy hkxy
  rw [mul_comm g k,show k*g = b from Int.ediv_mul_cancel hg] at h
  exact h.trans (mul_dvd_mul_right hD (x-y))

def roots (M D : ℕ) : Finset ℕ :=
  (range M).filter fun x => (M : ℤ) ∣ (x : ℤ)^2 + D

theorem card_roots {M D : ℕ} (hM : 0 < M) (hD : 0 < D) :
    (roots M D).card ≤ M.divisors.card * (2*D) := by
  by_cases hn : (roots M D).Nonempty
  · obtain ⟨t, ht⟩ := hn
    let f : ℕ → ℕ × ℕ :=
      fun x => (Int.gcd M ((x : ℤ) - t), (2*D*x)/M)
    rw [← card_range (2*D), ← card_product]
    apply card_le_card_of_injOn f
    · intro x hx
      have l := mem_range.mp (mem_filter.mp hx).1
      refine mem_product.mpr ⟨Nat.mem_divisors.mpr ⟨?_, hM.ne'⟩, mem_range.mpr ?_⟩
      · exact Int.natCast_dvd_natCast.mp (Int.gcd_dvd_left _ _)
      · exact (Nat.div_lt_iff_lt_mul hM).mpr (Nat.mul_lt_mul_of_pos_left l (by omega))
    intro x hx y hy e
    obtain ⟨eg,ec⟩ := Prod.mk.inj e
    have h := root_diff (b := (M : ℤ)) (by omega) (mem_filter.mp ht).2
      (mem_filter.mp hx).2 (mem_filter.mp hy).2 eg
    rw [mul_sub] at h
    have m : (2*(D : ℤ)*y) % M = (2*D*x) % M := Int.modEq_of_dvd h
    have d : (2*(D : ℤ)*x) / M = (2*D*y) / M := by exact_mod_cast ec
    have u := Int.emod_add_mul_ediv (2*(D : ℤ)*x) M
    have v := Int.emod_add_mul_ediv (2*(D : ℤ)*y) M
    rw [m, ← d, u] at v
    exact Int.ofNat_inj.mp (mul_left_cancel₀ (by omega : 2*(D : ℤ) ≠ 0) v)
  · simp [not_nonempty_iff_eq_empty.mp hn]

end Binary

end ArithmeticCloud
