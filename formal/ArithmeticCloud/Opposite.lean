import ArithmeticCloud.Words

/-! Opposite initial letters: the relative quaternion controls the cap and has at most six preimages. -/
open Finset
namespace ArithmeticCloud
set_option maxHeartbeats 1200000


namespace Q

def near (n r B : ℕ) (p : Q × Q) : Prop :=
  gap p.1 p.2 * r ≤ (B:ℤ)*4^n

instance (n r B : ℕ) (p : Q × Q) : Decidable (near n r B p) := by unfold near; infer_instance

def pairs (n r B : ℕ) :=
  (words n ×ˢ words n).filter (near n r B)

noncomputable def opp (n r B : ℕ) : Finset (Q × Q) := by
  classical
  exact (pairs n r B).filter fun p => leader p.1 false ∧ leader p.2 true

theorem opp_iff {n r B : ℕ} {p : Q × Q} :
    p ∈ opp n r B ↔ p ∈ pairs n r B ∧ leader p.1 false ∧ leader p.2 true := by
  classical
  unfold opp
  exact mem_filter

def rel (p : Q × Q) := bar p.1 * p.2

theorem norm_of_pair {n r B : ℕ} {p : Q × Q} (h : p ∈ pairs n r B) :
    N p.1 = 2^n ∧ N p.2 = 2^n := by
  have u := mem_product.mp (mem_filter.mp h).1
  exact ⟨word_norm u.1,word_norm u.2⟩

theorem rel_norm {n r B : ℕ} {p : Q × Q} (h : p ∈ pairs n r B) :
    N (rel p) = 4^n := by
  have e := norm_of_pair h
  rw [rel,N_mul,N_bar,e.1,e.2,← mul_pow]
  rfl

theorem rel_control {n r B : ℕ} {p : Q × Q} (h : p ∈ pairs n r B) :
    (h₂ (rel p))^2 * (r:ℤ) ≤ (((B*4^n):ℕ):ℤ) ∧
    (h₃ (rel p))^2 * (r:ℤ) ≤ (((B*4^n):ℕ):ℤ) := by
  have e := norm_of_pair h
  have g := (mem_filter.mp h).2
  rw [near,gap_equal _ _ (e.1.trans e.2.symm)] at g
  unfold rel
  push_cast
  have a := mul_nonneg (sq_nonneg (h₂ (bar p.1*p.2))) (Int.natCast_nonneg r)
  have b := mul_nonneg (sq_nonneg (h₃ (bar p.1*p.2))) (Int.natCast_nonneg r)
  constructor <;> linarith

theorem multiplicity (n r B : ℕ) (z : Q) :
    ((opp n r B).filter fun p => rel p = z).card ≤ 6 := by
  let S := (opp n r B).filter fun p => rel p = z
  by_cases h : S.Nonempty
  · obtain ⟨p,hp⟩ := h
    obtain ⟨hP,hp'⟩ := mem_filter.mp hp
    obtain ⟨hw,hl,hr⟩ := opp_iff.mp hP
    have sub : S ⊆ units.image (fun v => (v*p.1,v*p.2)) := by
      intro q hq
      obtain ⟨hQ,hq'⟩ := mem_filter.mp hq
      obtain ⟨v,hv,hx,hy⟩ := associates n hl hr (norm_of_pair hw).1
        (norm_of_pair (opp_iff.mp hQ).1).1 (hp'.trans hq'.symm)
      exact mem_image.mpr ⟨v,mem_units hv, Prod.ext hx.symm hy.symm⟩
    exact (card_le_card sub).trans (card_image_le.trans (le_of_eq card_units))
  · change S.card ≤ 6
    rw [not_nonempty_iff_eq_empty.mp h]
    simp

theorem opposite_bound (n r B : ℕ) (hr : 0 < r) :
    (opp n r B).card*r ≤ 6*Binary.cost n*(8*(B*4^n)+2*r) := by
  let T := (opp n r B).image rel
  have ht : ∀ p ∈ T, N p = 4^n := by
    intro p h
    obtain ⟨q,hq,rfl⟩ := mem_image.mp h
    exact rel_norm (opp_iff.mp hq).1
  have hv : ∀ p ∈ T, ((tag false p).1-(0:ℤ))^2*(r:ℤ) ≤ (((B*4^n):ℕ):ℤ) ∧
      ((tag false p).2-(0:ℤ))^2*(r:ℤ) ≤ (((B*4^n):ℕ):ℤ) := by
    intro p h
    obtain ⟨q,hq,rfl⟩ := mem_image.mp h
    simpa only [tag, sub_zero] using rel_control (opp_iff.mp hq).1
  have u := slab hr (le_refl ((4:ℤ)^n)) false (0,0) T ht hv
  have ht' : ∀ p ∈ opp n r B, rel p ∈ T := fun _ h => mem_image_of_mem _ h
  have e := card_le_mul_card_image_of_maps_to ht' 6 (fun p _ => multiplicity n r B p)
  rw [mul_assoc 6]
  exact (Nat.mul_le_mul_right r e).trans (by rw [mul_assoc]; exact Nat.mul_le_mul_left _ u)

end Q

end ArithmeticCloud
