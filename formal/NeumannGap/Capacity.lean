import NeumannGap.Small

/-! Neumann's capacity estimate with a fully explicit range. -/
namespace NeumannGap
open DigitTPP Finset
open Fintype (card)
variable {G I J K : Type*} [Group G] [DecidableEq G] [Fintype G]
  [Fintype I] [Fintype J] [Fintype K] {x : I → G} {y : J → G} {z : K → G}

private lemma arithmetic (a b c n : ℕ) (ha : b ≤ a) (hb : c ≤ b) (hc : 1 ≤ c) (hn : 21 ≤ n)
    (size : a * b + a * c ≤ n + a)
    (at21 : n = 21 → a = 4 → b = 3 → c = 3 → False)
    (at25 : n = 25 → a*b*c ≤ 25)
    (hard : n < a * c + a * b → 1 + b ^ 2 * (c - 1) ≤ n) :
    8 * (a * b * c)^2 ≤ n^3 := by
  by_contra! bad
  have hp : 0 < a := by omega
  have hb' : 0 < b := by omega
  have small (v : ℕ) (h : a * v ≤ n) : n * v ^ 2 < 8 * b ^ 2 * c ^ 2 := by
    have h' := Nat.mul_le_mul_left n (Nat.pow_le_pow_left h 2)
    apply Nat.lt_of_mul_lt_mul_left (a := a^2)
    nlinarith only [h', bad]
  have close : n < a * c + a * b := by
    by_contra! ge
    have h := small (b+c) (by nlinarith)
    have hab : b * (b+c) ≤ n := by nlinarith [Nat.mul_le_mul_right (b+c) ha]
    have hs : 8 * b * c^2 ≤ (b+c)^3 := by
      have a₁ : 4*b*c ≤ (b+c)^2 := by nlinarith [sq_nonneg ((b : ℤ) - c)]
      have a₂ : 2*c ≤ b+c := by omega
      nlinarith only [Nat.mul_le_mul a₁ a₂]
    nlinarith only [h, Nat.mul_le_mul_right ((b+c)^2) hab, Nat.mul_le_mul_left b hs]
  let w := b + c - 1
  have hw : w + 1 = b + c := by unfold w; omega
  have h := small w (by nlinarith only [size,congrArg (fun t => a*t) hw])
  have s : (c-1)*w^2 < 8*c^2 := by
    apply Nat.lt_of_mul_lt_mul_left (a := b^2)
    nlinarith only [h, Nat.mul_le_mul_right (w^2) (hard close)]
  have hi : c ≤ 3 := by
    by_contra! large
    have hw' : 7*c ≤ 4*w := by omega
    have h3 : 3 ≤ c-1 := by omega
    nlinarith only [s, Nat.mul_le_mul_right (w^2) h3,
      Nat.pow_le_pow_left hw' 2, Nat.zero_le (c^2)]
  have h21 := Nat.mul_le_mul_right (w^2) hn
  rcases (show c = 1 ∨ c = 2 ∨ c = 3 by omega) with rfl|rfl|rfl
  · have : w = b := by omega
    rw [this] at h h21
    nlinarith
  · have hw' : w ≤ 5 := by
      by_contra! h6
      nlinarith [Nat.pow_le_pow_left h6 2]
    rcases (show b = 2 ∨ b = 3 ∨ b = 4 by omega) with rfl|rfl|rfl <;>
      norm_num [w] at h <;> omega
  · have hw' : w ≤ 5 := by
      by_contra! h6
      nlinarith [Nat.pow_le_pow_left h6 2]
    have : b = 3 := by omega
    subst b
    norm_num [w] at h
    by_cases h25 : n = 25
    · exact bad.not_ge (by rw [h25]; exact (Nat.mul_le_mul_left 8
        (Nat.pow_le_pow_left (at25 h25) 2)).trans (by decide))
    have hn' : n ≤ 24 := by omega
    have ha' : a ≤ 4 := by omega
    have ge : a = 4 := by
      by_contra! ne
      have t : a * 3 * 3 ≤ 27 := by omega
      exact bad.not_ge ((Nat.mul_le_mul_left 8 (Nat.pow_le_pow_left t 2)).trans
        ((by decide : 8 * 27^2 ≤ 21^3).trans (Nat.pow_le_pow_left hn 3)))
    by_cases h1 : n = 21
    · exact at21 h1 ge rfl rfl
    have ht : 22 ≤ n := by omega
    rw [ge] at bad
    exact bad.not_ge ((by decide : 8 * (4*3*3)^2 ≤ 22^3).trans (Nat.pow_le_pow_left ht 3))

omit [DecidableEq G] in
lemma ordered_capacity [Nonempty I] [Nonempty J] [Nonempty K] (H : UniqueTriple x y z)
    (ha : card J ≤ card I) (hb : card K ≤ card J) (hn : 21 ≤ card G) :
    8 * (card I * card J * card K)^2 ≤ card G^3 := by
  classical
  exact arithmetic _ _ _ _ ha hb Fintype.card_pos hn (neumann H) (exclude21 H)
    (exclude25 H) (cubic (flip H))

omit [DecidableEq G] in
theorem capacity [Nonempty I] [Nonempty J] [Nonempty K] (H : UniqueTriple x y z)
    (hn : 21 ≤ card G) :
    8 * (card I * card J * card K)^2 ≤ card G^3 := by
  rcases le_total (card J) (card I) with h|h
  · rcases le_total (card K) (card J) with s|s
    · exact ordered_capacity H h s hn
    rcases le_total (card K) (card I) with t|t
    · convert ordered_capacity (flip H) t s hn using 1; ring
    · convert ordered_capacity (rotate (rotate H)) t h hn using 1; ring
  · rcases le_total (card K) (card I) with s|s
    · convert ordered_capacity (flip (rotate H)) h s hn using 1; ring
    rcases le_total (card K) (card J) with t|t
    · convert ordered_capacity (rotate H) t s hn using 1; ring
    · convert ordered_capacity (flip (rotate (rotate H))) t h hn using 1; ring

end NeumannGap
