import ArithmeticCloud.Opposite

/-! Summing over the possible lengths of the common prefix. -/
open Finset
namespace ArithmeticCloud
set_option maxHeartbeats 1200000


namespace Q

def extend (b : Bool) (u : Q × Q) := (gen b * u.1,gen b * u.2)

theorem decompose {n : ℕ} {p : Q} (h : p ∈ words (n+1)) :
    ∃ a q, q ∈ words n ∧ gen a * q = p := by
  rw [words, mem_union] at h
  rcases h with h | h
  · obtain ⟨q,hq,rfl⟩ := mem_image.mp h
    exact ⟨false,q,hq,rfl⟩
  · obtain ⟨q,hq,rfl⟩ := mem_image.mp h
    exact ⟨true,q,hq,rfl⟩

theorem same_first {n r B : ℕ} {p q : Q} (a : Bool) (hp : p ∈ words n)
    (hq : q ∈ words n) (h : (gen a*p,gen a*q) ∈ pairs (n+1) r B) :
    (gen a*p,gen a*q) ∈ (pairs n r B).image (extend a) := by
  refine mem_image.mpr ⟨(p,q),mem_filter.mpr ⟨mem_product.mpr ⟨hp,hq⟩,?_⟩,rfl⟩
  have g := (mem_filter.mp h).2
  simp only [near, gap_prefix a p q ((word_norm hp).trans (word_norm hq).symm),pow_succ] at g
  change gap p q * (r:ℤ) ≤ (B:ℤ)*4^n
  linarith

theorem swap {n r B : ℕ} {p q : Q} (h : (p,q) ∈ pairs n r B) :
    (q,p) ∈ pairs n r B := by
  obtain ⟨hw,hg⟩ := mem_filter.mp h
  obtain ⟨hp,hq⟩ := mem_product.mp hw
  refine mem_filter.mpr ⟨mem_product.mpr ⟨hq,hp⟩, ?_⟩
  change gap q p * (r:ℤ) ≤ (B:ℤ)*4^n
  rw [gap_symm]
  exact hg

theorem recursion (n r B : ℕ) :
    (pairs (n+1) r B).card ≤ 2*(pairs n r B).card + 2*(opp (n+1) r B).card := by
  let L := pairs n r B
  let H := opp (n+1) r B
  have cover : pairs (n+1) r B ⊆
      ((L.image (extend false)) ∪ L.image (extend true)) ∪ (H ∪ H.image Prod.swap) := by
    rintro ⟨p,q⟩ h
    have hw := mem_product.mp (mem_filter.mp h).1
    obtain ⟨a,x,hx,he⟩ := decompose hw.1
    obtain ⟨b,y,hy,hf⟩ := decompose hw.2
    change gen a * x = p at he
    change gen b * y = q at hf
    subst p q
    rw [mem_union,mem_union,mem_union]
    cases a <;> cases b
    · exact Or.inl (Or.inl (same_first false hx hy h))
    · exact Or.inr (Or.inl (opp_iff.mpr ⟨h,word_leader false hx,word_leader true hy⟩))
    · exact Or.inr (Or.inr (mem_image.mpr
        ⟨_,opp_iff.mpr ⟨swap h,word_leader false hy,word_leader true hx⟩,rfl⟩))
    · exact Or.inl (Or.inr (same_first true hx hy h))
  rw [two_mul, two_mul]
  exact (card_le_card cover).trans ((card_union_le _ _).trans
    (Nat.add_le_add ((card_union_le _ _).trans (Nat.add_le_add card_image_le card_image_le))
      ((card_union_le _ _).trans (Nat.add_le_add le_rfl card_image_le))))

theorem recursive_budget (n r B : ℕ) (hr : 0 < r) :
    (pairs n r B).card*r + 24*Binary.cost n*r ≤
      Binary.cost n * (25*r*2^n + 192*B*4^n) := by
  induction n with
  | zero =>
    have h0 : (pairs 0 r B).card ≤ 1 :=
      (card_filter_le _ _).trans (by simp [words_card])
    have h := Nat.mul_le_mul_right r (h0.trans (Binary.cost_pos 0))
    rw [pow_zero,pow_zero]
    nlinarith
  | succ n ih =>
    let C := Binary.cost (n+1)
    have pm : Binary.cost n ≤ C := Binary.cost_mono (by omega)
    have hm : (pairs n r B).card*r + 24*C*r ≤ C*(25*r*2^n + 192*B*4^n) := by
      have step : 24*r ≤ 25*r*2^n + 192*B*4^n := by
        have h := Nat.mul_le_mul_left (25*r) (Nat.one_le_pow n 2 (by decide))
        omega
      have h1 := Nat.mul_le_mul pm (Nat.sub_le_sub_right (le_refl (25*r*2^n + 192*B*4^n)) (24*r))
      rw [Nat.mul_sub, Nat.mul_sub] at h1
      have h2 := Nat.mul_le_mul_left C step
      rw [show 24*C*r = C*(24*r) by ring]
      rw [show 24*Binary.cost n*r = Binary.cost n*(24*r) by ring] at ih
      omega
    have he := Nat.mul_le_mul_right r (recursion n r B)
    have ho := opposite_bound (n+1) r B hr
    change (opp (n+1) r B).card*r ≤ 6*C*(8*(B*4^(n+1))+2*r) at ho
    change (pairs (n+1) r B).card*r + 24*C*r ≤ C*(25*r*2^(n+1)+192*B*4^(n+1))
    rw [pow_succ, pow_succ]
    rw [pow_succ] at ho
    linarith

/-- Integer version of the small displacement estimate, at any positive denominator. -/
theorem axis_bound (n r B : ℕ) (hr : 0 < r) :
    (pairs n r B).card*r ≤ Binary.cost n * (25*r*2^n + 192*B*4^n) :=
  (Nat.le_add_right _ _).trans (recursive_budget n r B hr)

end Q

end ArithmeticCloud
