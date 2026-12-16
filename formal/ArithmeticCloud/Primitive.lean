import ArithmeticCloud.Roots

/-! A primitive integral solution of x²+D y²=M yields a square root of -D modulo M, with fibres of size ≤ 2. -/
open Finset
namespace ArithmeticCloud
set_option maxHeartbeats 1200000


namespace Binary

def form (D : ℕ) (p : ℤ × ℤ) := p.1^2 + (D:ℤ)*p.2^2

def inv (D : ℕ) (p : ℤ × ℤ) : ℤ :=
  let a := Int.gcdA p.1 p.2
  let b := Int.gcdB p.1 p.2
  2*p.1*a*b + (b^2-D*a^2)*p.2

def key (M D : ℕ) (p : ℤ × ℤ) : ℕ := ((p.1*inv D p) % (M : ℤ)).toNat

theorem key_spec {M D : ℕ} (hM : 0 < M) {p : ℤ × ℤ}
    (h : form D p = M) (hg : Int.gcd p.1 p.2 = 1) :
    key M D p ∈ roots M D ∧ (key M D p : ℤ) * p.2 ≡ p.1 [ZMOD M] := by
  have hi : inv D p * p.2 ≡ 1 [ZMOD M] := by
    apply Int.modEq_of_dvd
    refine ⟨(Int.gcdA p.1 p.2)^2, ?_⟩
    rw [← h]
    have u := Int.gcd_eq_gcd_ab p.1 p.2
    rw [hg, Nat.cast_one] at u
    calc
      _ = (p.1 * p.1.gcdA p.2 + p.2 * p.1.gcdB p.2)^2 - inv D p*p.2 := by
        rw [← u, one_pow]
      _ = _ := by dsimp [inv, form]; ring
  have hr : (key M D p : ℤ) = (p.1*inv D p) % (M : ℤ) := by
    unfold key
    rw [Int.ofNat_toNat, max_eq_left (Int.emod_nonneg _ (by omega))]
  have hm : (key M D p : ℤ) ≡ p.1*inv D p [ZMOD M] := by rw [hr]; exact Int.mod_modEq _ _
  have me : (key M D p : ℤ) * p.2 ≡ p.1 [ZMOD M] := by
    apply (hm.mul_right p.2).trans
    rw [mul_assoc]
    simpa using hi.mul_left p.1
  refine ⟨mem_filter.mpr ⟨mem_range.mpr ?_, ?_⟩, me⟩
  · have hx := Int.emod_lt_of_pos (p.1*inv D p) (by omega : (0:ℤ)<M)
    omega
  · apply Int.modEq_zero_iff_dvd.mp
    apply ((hm.pow 2).add_right (D:ℤ)).trans
    have e : (p.1*inv D p)^2 + (D:ℤ)*(inv D p*p.2)^2 ≡ 0 [ZMOD M] := by
      apply Int.modEq_zero_iff_dvd.mpr
      refine ⟨inv D p^2, ?_⟩
      rw [← h]; unfold form; ring
    have z := ((hi.pow 2).mul_left (D:ℤ)).add_left ((p.1*inv D p)^2)
    rw [one_pow, mul_one] at z
    exact z.symm.trans e

theorem determinant {M D : ℕ} (hM : 0 < M) (hD : 1 < D) {p q : ℤ × ℤ}
    (hp : form D p = M) (hq : form D q = M)
    (hd : (M:ℤ) ∣ p.1*q.2 - p.2*q.1) : p = q ∨ p = (-q.1,-q.2) := by
  let u := p.1*q.1 + (D:ℤ)*p.2*q.2
  let v := p.1*q.2 - p.2*q.1
  have h : u^2 + D*v^2 = (M:ℤ)^2 := by
    calc
      _ = form D p * form D q := by dsimp [u,v,form]; ring
      _ = _ := by rw [hp,hq,sq]
  have hn : (M:ℤ) ≠ 0 := by omega
  have hv : v = 0 := by
    by_contra he
    obtain ⟨w, hw⟩ := hd
    change v = (M:ℤ)*w at hw
    have hw' : w ≠ 0 := fun h0 => he (by rw [hw,h0,mul_zero])
    have w2 : 1 ≤ w^2 := by
      rcases lt_or_gt_of_ne hw' with t | t
      · nlinarith [show w ≤ -1 by omega]
      · nlinarith [show 1 ≤ w by omega]
    have hm2 := sq_pos_of_ne_zero hn
    have h1 : (M:ℤ)^2 ≤ v^2 := by rw [hw,mul_pow]; nlinarith
    have h2 : (2:ℤ) * v^2 ≤ D*v^2 := by
      exact mul_le_mul_of_nonneg_right (by omega) (sq_nonneg _)
    nlinarith [sq_nonneg u]
  rw [hv, sq (0:ℤ), zero_mul, mul_zero, add_zero] at h
  have ha : (M:ℤ)*p.1 = u*q.1 + D*v*q.2 := by rw [← hq]; dsimp [u,v,form]; ring
  have hb : (M:ℤ)*p.2 = u*q.2 - v*q.1 := by rw [← hq]; dsimp [u,v,form]; ring
  rw [hv] at ha hb
  rcases eq_or_eq_neg_of_sq_eq_sq u (M:ℤ) h with e | e
  · left
    apply Prod.ext
    · exact mul_left_cancel₀ hn (by simpa [e] using ha)
    · exact mul_left_cancel₀ hn (by simpa [e] using hb)
  · right
    apply Prod.ext
    · exact mul_left_cancel₀ hn (by simpa [e] using ha)
    · exact mul_left_cancel₀ hn (by simpa [e] using hb)

theorem primitive_card {M D : ℕ} (hM : 0 < M) (hD : 1 < D)
    (P : Finset (ℤ × ℤ)) (hp : ∀ p ∈ P, form D p = M ∧ Int.gcd p.1 p.2 = 1) :
    P.card ≤ 4*D*M.divisors.card := by
  have tag : ∀ p ∈ P, key M D p ∈ roots M D ∧
      (key M D p : ℤ)*p.2 ≡ p.1 [ZMOD M] :=
    fun p h => key_spec hM (hp p h).1 (hp p h).2
  have hf : ∀ t ∈ roots M D, (P.filter fun p => key M D p = t).card ≤ 2 := by
    intro t _
    let F := P.filter fun p => key M D p = t
    by_cases h : F.Nonempty
    · obtain ⟨q, hq⟩ := h
      obtain ⟨hQ, hqt⟩ := mem_filter.mp hq
      have sub : F ⊆ {q,(-q.1,-q.2)} := by
        intro p hp'
        obtain ⟨hP, hpt⟩ := mem_filter.mp hp'
        simp only [mem_insert, mem_singleton]
        apply determinant hM hD (hp _ hP).1 (hp _ hQ).1
        apply Int.modEq_iff_dvd.mp
        have a := (tag p hP).2.mul_right q.2
        have b := (tag q hQ).2.mul_left p.2
        rw [hpt] at a
        rw [hqt, ← mul_assoc, mul_comm p.2] at b
        exact b.symm.trans a
      exact (card_le_card sub).trans ((card_insert_le _ _).trans (by simp))
    · change F.card ≤ 2
      rw [not_nonempty_iff_eq_empty.mp h]; simp
  have h := card_le_mul_card_image_of_maps_to (f:=key M D)
    (fun p h => (tag p h).1) 2 hf
  exact h.trans <| (Nat.mul_le_mul_left 2 (card_roots hM (by omega : 0 < D))).trans (le_of_eq (by ring))

end Binary

end ArithmeticCloud
