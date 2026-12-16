import ArithmeticCloud.Axis

/-! The sine-half-angle bound. A cap projects into two possible coordinate boxes. -/
open Finset
namespace ArithmeticCloud
set_option maxHeartbeats 1200000


namespace Q

def angular (n : ℕ) (p q : Q) := 36*(4:ℤ)^n - (h₀ (bar p*q))^2

def nearAngle (n r B : ℕ) (p : Q × Q) : Prop :=
  angular n p.1 p.2 * r ≤ (B:ℤ)*4^n

instance (n r B : ℕ) (p : Q × Q) : Decidable (nearAngle n r B p) := by
  unfold nearAngle
  infer_instance

def angPairs (n r B : ℕ) := (words n ×ˢ words n).filter (nearAngle n r B)

theorem trace_eq (p q : Q) :
    6*h₀ (bar p*q) = h₀ p*h₀ q + 3*h₁ p*h₁ q + 5*h₂ p*h₂ q + 15*h₃ p*h₃ q := by
  dsimp [h₀,h₁,h₂,h₃,mul_def,times,bar]
  ring

theorem angle_control {n r B : ℕ} {p q : Q} (hp : p ∈ words n) (hq : q ∈ words n)
    (h : nearAngle n r B (p,q)) (s : ℤ) (hs : s = 1 ∨ s = -1) (ht : 0 ≤ s*h₀ (bar p*q)) :
    (h₂ q-s*h₂ p)^2 * (r:ℤ) ≤ (((2*B*2^n):ℕ):ℤ) ∧
    (h₁ q-s*h₁ p)^2 * (r:ℤ) ≤ (((2*B*2^n):ℕ):ℤ) := by
  let a := (2:ℤ)^n
  let z := s*h₀ (bar p*q)
  have hz : 0 ≤ z := ht
  have ha : 0 < a := pow_pos (by decide) n
  have he : (h₀ q - s*h₀ p)^2 + 3*(h₁ q - s*h₁ p)^2 +
      5*(h₂ q - s*h₂ p)^2 + 15*(h₃ q - s*h₃ p)^2 = 12*(6*a-z) := by
    have e := ellipsoid p
    have f := ellipsoid q
    rw [word_norm hp] at e
    rw [word_norm hq] at f
    unfold a z
    rcases hs with rfl|rfl <;> linarith [trace_eq p q]
  have h1 := sq_nonneg (h₁ q-s*h₁ p)
  have h2 := sq_nonneg (h₂ q-s*h₂ p)
  have h3 := sq_nonneg (h₃ q-s*h₃ p)
  have h0 := sq_nonneg (h₀ q-s*h₀ p)
  have e0 : 0 ≤ 6*a-z := by linarith
  have id : (4:ℤ)^n = a*a := by unfold a; rw [← mul_pow]; rfl
  have ha' : angular n p q = (6*a-z)*(6*a+z) := by
    unfold angular z
    rw [id]
    rcases hs with rfl|rfl <;> ring
  change angular n p q * (r:ℤ) ≤ (B:ℤ)*4^n at h
  rw [id,ha'] at h
  have hg : 12*(6*a-z)*(r:ℤ) ≤ 2*B*a := by
    apply le_of_mul_le_mul_right _ ha
    linarith [mul_nonneg (mul_nonneg e0 hz) (Int.natCast_nonneg r)]
  push_cast
  constructor
  · exact (mul_le_mul_of_nonneg_right (by linarith : (h₂ q-s*h₂ p)^2 ≤ 12*(6*a-z))
      (Int.natCast_nonneg r)).trans hg
  · exact (mul_le_mul_of_nonneg_right (by linarith : (h₁ q-s*h₁ p)^2 ≤ 12*(6*a-z))
      (Int.natCast_nonneg r)).trans hg

def sector (n r B : ℕ) (p : Q) (s : ℤ) := (words n).filter fun q =>
  nearAngle n r B (p,q) ∧ 0 ≤ s*h₀ (bar p*q)

theorem sector_card {n r B : ℕ} {p : Q} (hp : p ∈ words n)
    (s : ℤ) (hs : s = 1 ∨ s = -1) (hr : 0 < r) :
    (sector n r B p s).card*r ≤ Binary.cost n * (8*(2*B*2^n)+2*r) := by
  apply slab hr (pow_le_pow_left₀ (by decide) (by decide : (2:ℤ) ≤ 4) n)
    true (s*h₂ p,s*h₁ p) _ (fun _ h => word_norm (mem_filter.mp h).1)
  intro q hq
  obtain ⟨h₁,h₂,h₃⟩ := mem_filter.mp hq
  exact angle_control hp h₁ h₂ s hs h₃

theorem angle_bound (n r B : ℕ) (hr : 0 < r) :
    (angPairs n r B).card*r ≤ Binary.cost n * (4*r*2^n + 32*B*4^n) := by
  have hm : ∀ p ∈ angPairs n r B, Prod.fst p ∈ words n :=
    fun _ h => (mem_product.mp (mem_filter.mp h).1).1
  let m := 2 * (Binary.cost n * (8*(2*B*2^n)+2*r))
  have hf : ∀ p ∈ words n, ((angPairs n r B).filter fun q => Prod.fst q = p).card ≤ m/r := by
    intro p hp
    have sub : ((angPairs n r B).filter fun q => Prod.fst q = p) ⊆
        ((sector n r B p 1) ∪ sector n r B p (-1)).image (fun q => (p,q)) := by
      rintro ⟨x,y⟩ h
      obtain ⟨hx,he⟩ := mem_filter.mp h
      change x = p at he
      subst x
      obtain ⟨ha,hb⟩ := mem_filter.mp hx
      have hy := (mem_product.mp ha).2
      refine mem_image.mpr ⟨y,mem_union.mpr ?_,rfl⟩
      rcases le_total 0 (h₀ (bar p*y)) with a | a
      · exact Or.inl (mem_filter.mpr ⟨hy,hb,by simpa using a⟩)
      · exact Or.inr (mem_filter.mpr ⟨hy,hb,by simpa using a⟩)
    apply (card_le_card sub).trans
    apply card_image_le.trans
    apply (card_union_le _ _).trans
    rw [Nat.le_div_iff_mul_le hr, add_mul]
    unfold m
    rw [two_mul]
    exact Nat.add_le_add (sector_card hp _ (Or.inl rfl) hr) (sector_card hp _ (Or.inr rfl) hr)
  have hw := card_le_mul_card_image_of_maps_to hm _ hf
  rw [words_card] at hw
  apply (Nat.mul_le_mul_right r hw).trans
  calc
    _ = r*(m/r)*2^n := by ring
    _ ≤ m*2^n := Nat.mul_le_mul_right _ (Nat.mul_div_le _ _)
    _ = _ := by
      unfold m
      rw [show (4:ℕ)^n = 2^n*2^n by rw [← mul_pow]; rfl]
      ring

end Q

end ArithmeticCloud
