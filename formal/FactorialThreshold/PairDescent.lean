import FactorialThreshold.Thicken

noncomputable section
namespace FactorialThreshold
open Finset Function Module ExteriorSieve
open scoped Classical

variable {K V W : Type} [Field K] [AddCommGroup V] [Module K V]
  [AddCommGroup W] [Module K W] {h : ℕ}

variable [FiniteDimensional K V] {A B S J : Submodule K V} {L : Submodule K (Alt K V 2)}
  {F : Finset (Alt K V 2)} {f g : Alt K V 2} {d u m n a b : ℕ}


variable [Finite K] {y : ℕ}

/-- Counting hypotheses needed on smaller ambient spaces. -/
def Smaller (L : Submodule K (Alt K V 2)) (a y : ℕ) :=
  ∀ J : Submodule K V, 0 < cod J → Cap (residue J L) (2*a) →
    ∀ Y : Finset (Alt K J 2), (∀ g ∈ Y, g ∈ residue J L) →
      ∀ t, (∀ g ∈ Y, arank g = t) → Y.card ≤ Nat.card K ^ ((a+128*y)*t)

def fee (J : Submodule K V) (f : Alt K V 2) :=
  cod (polar f (core f (J ⊔ rad f)))

omit [Finite K] in
lemma fee_half (J : Submodule K V) (f : Alt K V 2) :
    2*fee J f + arank (restrict2 J f) ≤ arank f := polar_half rfl

omit [Finite K] in
lemma fee_fresh (h : J ≤ A) (f : Alt K V 2) :
    fee J f + arank (restrict2 J f) + cod A ≤ cod (A ⊓ rad f) := by
  have h₁ := core_cod (f := f) (S := J) rfl
  have h₂ := polar_cod (core_rad (show rad f ≤ J ⊔ rad f from le_sup_right))
  have h₃ := cod_antitone (sup_le_sup_right h (rad f))
  have := cod_lattice A (rad f)
  unfold arank at *
  unfold fee
  omega

lemma pay_round (hj : u ≤ 4*y) (hp : 0 < d) (hd : d ≤ y) :
    (2*u+4+2*d)*d + (1+d) ≤ 16*y*d := by
  have : 2*u+4+2*d ≤ 14*y := by omega
  nlinarith only [Nat.mul_le_mul_right d this,hp,
    Nat.le_mul_of_pos_left d (show 0 < y by omega)]

set_option maxHeartbeats 700000 in
lemma step_count (hc : Cap L (2*a)) (hF : ∀ f ∈ F, f ∈ L)
    (hd : ∀ f ∈ F, arank f = d) (hp : 0 < d) (hdy : d ≤ y)
    (hm : finrank K L ≤ a*y) (ih : Smaller L a y)
    (ha : 0 < cod A) (hb : cod A ≤ 3*y)
    (hk : ∀ J ≤ A, ∀ f ∈ F, 2*a*fee J f + (a+128*y)*arank (restrict2 J f) + 16*y*d ≤ n) :
    2*F.card ≤ Nat.card K ^ n := by
  rcases F.eq_empty_or_nonempty with he|hen
  · simp [he]
  obtain ⟨J,hj,hj',hc'⟩ := thicken
    (hm.trans (Nat.mul_le_mul_right y (show a ≤ 2*a by omega))) A
  have h0 (f) (hf : f ∈ F) : arank (restrict2 J f) ≤ d :=
    (Nat.le_add_right _ _).trans ((rank_drop J f).trans (hd f hf).le)
  obtain ⟨t,ht,hX,hc''⟩ := largest_layer F (fun f => arank (restrict2 J f)) hen h0
  let X := F.filter fun f => arank (restrict2 J f) = t
  have hx : X ⊆ F := filter_subset ..
  obtain ⟨x,hx'⟩ := hX
  have hy (g) (hg : g ∈ X.image (restrict2 J)) : g ∈ residue J L ∧ arank g = t := by
    obtain ⟨f,hf,rfl⟩ := mem_image.mp hg
    exact ⟨⟨f,hF _ (hx hf),rfl⟩,(mem_filter.mp hf).2⟩
  have hi := ih J (ha.trans_le (cod_antitone hj)) hc' _
    (fun g hg => (hy g hg).1) t (fun g hg => (hy g hg).2)
  let b := n - ((a+128*y)*t + 16*y*d)
  have hy' (f) (hf : f ∈ X) : 2*a*fee J f + (a+128*y)*t + 16*y*d ≤ n := by
    rw [← (mem_filter.mp hf).2]
    exact hk J hj f (hx hf)
  have hu : X.card ≤ Nat.card K ^ (b+(2*cod J+4+2*d)*d) * (X.image (restrict2 J)).card := by
    apply card_le_mul_card_image
    intro g hg
    apply lift_debit hc
    · exact fun f hf => hF _ (hx (mem_filter.mp hf).1)
    · exact fun f hf => (hd _ (hx (mem_filter.mp hf).1)).le
    · exact fun f hf => (mem_filter.mp hf).2
    · exact (hy _ hg).2.le.trans ht
    intro f hf
    change 2*a*fee J f ≤ b
    unfold b
    have := hy' f (mem_filter.mp hf).1
    omega
  have hv : 2*(d+1) ≤ Nat.card K ^ (1+d) := by
    rw [pow_add,pow_one]
    exact Nat.mul_le_mul (two_field K) ((show d+1 ≤ 2^d from Nat.lt_two_pow_self).trans
      (Nat.pow_le_pow_left (two_field K) _))
  apply (Nat.mul_le_mul_left 2 hc'').trans
  rw [←mul_assoc]
  apply (Nat.mul_le_mul hv (hu.trans (Nat.mul_le_mul_left _ hi))).trans
  rw [←pow_add,←pow_add]
  apply Nat.pow_le_pow_right Nat.card_pos
  have := pay_round (show cod J ≤ 4*y by omega) hp hdy
  have := hy' x hx'
  unfold b
  omega


end FactorialThreshold
end
