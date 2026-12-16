import ArithmeticCloud.Primitive

/-! Removal of the common divisor. -/
open Finset
namespace ArithmeticCloud
set_option maxHeartbeats 1200000


namespace Binary

def gcd (p : ℤ × ℤ) := Int.gcd p.1 p.2
def shrink (g : ℕ) (p : ℤ × ℤ) : ℤ × ℤ := (p.1/g, p.2/g)
def dilate (g : ℕ) (p : ℤ × ℤ) : ℤ × ℤ := (g*p.1, g*p.2)

theorem recover (p : ℤ × ℤ) : dilate (gcd p) (shrink (gcd p) p) = p := by
  apply Prod.ext
  · exact (mul_comm _ _).trans (Int.ediv_mul_cancel (Int.gcd_dvd_left _ _))
  · exact (mul_comm _ _).trans (Int.ediv_mul_cancel (Int.gcd_dvd_right _ _))

theorem form_dilate (D g : ℕ) (p : ℤ × ℤ) :
    form D (dilate g p) = (g:ℤ)^2 * form D p := by
  dsimp [form, dilate]; ring

theorem form_nonneg (D : ℕ) (p : ℤ × ℤ) : 0 ≤ form D p :=
  add_nonneg (sq_nonneg _) (mul_nonneg (Int.natCast_nonneg _) (sq_nonneg _))

theorem shrink_norm {M D : ℕ} {p : ℤ × ℤ} (hp : form D p = M) :
    M = gcd p ^ 2 * (form D (shrink (gcd p) p)).toNat := by
  apply Int.ofNat_inj.mp
  rw [Nat.cast_mul,Nat.cast_pow,Int.ofNat_toNat,max_eq_left (form_nonneg _ _),
    ← form_dilate,recover, hp]

theorem norm_gcd {M D : ℕ} (hM : 0 < M) {p : ℤ × ℤ} (hp : form D p = M) :
    gcd p ∈ M.divisors := by
  refine Nat.mem_divisors.mpr ⟨?_,hM.ne'⟩
  exact ⟨gcd p*(form D (shrink (gcd p) p)).toNat,(shrink_norm hp).trans (by ring)⟩

theorem card_form_pos {M D : ℕ} (hM : 0 < M) (hD : 1 < D) (P : Finset (ℤ × ℤ))
    (hp : ∀ p ∈ P, form D p = M) :
    P.card ≤ 4*D*M.divisors.card^2 := by
  rw [sq,← mul_assoc]
  apply card_le_mul_card_image_of_maps_to (f:=gcd) (fun p h => norm_gcd hM (hp p h))
  intro g hg
  let F := P.filter fun p => gcd p = g
  let T := F.image (shrink g)
  have pg : 0 < g := Nat.pos_of_ne_zero <|
    ne_zero_of_dvd_ne_zero hM.ne' (Nat.mem_divisors.mp hg).1
  have cg : ∀ p ∈ F, dilate g (shrink g p) = p := by
    intro p h
    rw [← (mem_filter.mp h).2, recover]
  have size : F.card = T.card :=
    (card_image_of_injOn (f:=shrink g) (s:=F) (by
      intro p hp' q hq he
      exact (cg p hp').symm.trans ((congrArg (dilate g) he).trans (cg q hq)))).symm
  by_cases he : F.Nonempty
  · obtain ⟨q,hq⟩ := he
    let b := (form D (shrink g q)).toNat
    have heq : M = g^2*b := by
      unfold b
      rw [← (mem_filter.mp hq).2]
      exact shrink_norm (hp q (mem_filter.mp hq).1)
    have pb : 0 < b := by
      by_contra! h
      rw [show b = 0 by omega,mul_zero] at heq
      omega
    have bd : b ∣ M := ⟨g^2,heq.trans (mul_comm _ _)⟩
    have ht : ∀ p ∈ T, form D p = b ∧ Int.gcd p.1 p.2 = 1 := by
      intro p ht
      obtain ⟨x,hx,rfl⟩ := mem_image.mp ht
      constructor
      · have hx' := shrink_norm (hp x (mem_filter.mp hx).1)
        rw [(mem_filter.mp hx).2,heq] at hx'
        have e := Nat.mul_left_cancel (pow_pos pg 2) hx'
        rw [e, Int.ofNat_toNat, max_eq_left (form_nonneg _ _)]
      · have h : gcd (dilate g (shrink g x)) = g := (congrArg gcd (cg x hx)).trans (mem_filter.mp hx).2
        dsimp [gcd, dilate] at h
        rw [Int.gcd_mul_left,Int.natAbs_natCast] at h
        exact Nat.mul_left_cancel pg (h.trans (Nat.mul_one g).symm)
    rw [size]
    exact (primitive_card pb hD T ht).trans
      (Nat.mul_le_mul_left _ (card_le_card (Nat.divisors_subset_of_dvd hM.ne' bd)))
  · change F.card ≤ _
    rw [not_nonempty_iff_eq_empty.mp he]
    simp

theorem card_form {M D : ℕ} (hD : 1 < D) (P : Finset (ℤ × ℤ))
    (hp : ∀ p ∈ P, form D p = M) :
    P.card ≤ 1 + 4*D*M.divisors.card^2 := by
  by_cases h : 0 < M
  · exact (card_form_pos h hD P hp).trans (by omega)
  have sub : P ⊆ {(0,0)} := by
    intro p hq
    have e := hp p hq
    rw [show M = 0 by omega, Nat.cast_zero] at e
    unfold form at e
    have u := sq_nonneg p.1
    have v := sq_nonneg p.2
    have w := mul_le_mul_of_nonneg_right (by omega : (1:ℤ) ≤ D) v
    apply mem_singleton.mpr
    apply Prod.ext
    · exact sq_eq_zero_iff.mp (by linarith)
    · exact sq_eq_zero_iff.mp (by linarith)
  exact (card_le_card sub).trans (by simp)

end Binary

end ArithmeticCloud
