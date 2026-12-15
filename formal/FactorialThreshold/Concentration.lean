import FactorialThreshold.FrugalCount

noncomputable section
namespace FactorialThreshold
open Finset Function Module ExteriorSieve
open scoped Classical

variable {K V W : Type} [Field K] [AddCommGroup V] [Module K V]
  [AddCommGroup W] [Module K W] {h : ℕ}

variable [FiniteDimensional K V] {A B S J : Submodule K V} {L : Submodule K (Alt K V 2)}
  {F : Finset (Alt K V 2)} {f g : Alt K V 2} {d u m n a b : ℕ}


variable [Finite K] {N y : ℕ}

lemma row_fund (h : 2*y ≤ N*d) (hp : 0 < d) (hy : 0 < y) :
    N + ((2*a+128*y)*(2*N*(d/8)) + 17*y*d*N + a*y) ≤ (a+128*y)*d*N := by
  have h1 : 4*(2*N*(d/8)) ≤ N*d := by
    nlinarith only [Nat.mul_le_mul_left N (show 8*(d/8) ≤ d by omega)]
  have h2 : N ≤ y*d*N := Nat.le_mul_of_pos_left _ (Nat.mul_pos hy hp)
  nlinarith only [Nat.mul_le_mul_left a h,Nat.mul_le_mul_left (2*a+128*y) h1,h2,
    Nat.zero_le (y*d*N)]

lemma frugal_bound (hd : ∀ f ∈ F, arank f = d)
    (hF : ∀ f ∈ F, f ∈ L) (hm : finrank K L ≤ a*y)
    (h : Increment F a y d) (hp : 0 < d) (hy : 0 < y)
    (hN : 0 < N) (hlo : 2*y ≤ N*d) (hhi : N*d ≤ 3*y)
    (ha : ∀ A : Submodule K V, cod A ≤ N*d →
      F.card ≤ 2*(F.filter (fun f => cod (rad f ⊔ A) ≤ d/8)).card) :
    F.card ≤ Nat.card K ^ ((a+128*y)*d) := by
  obtain ⟨I,hI,hv⟩ := make_frugal hd ha
  have ht : (I.image total).card ≤ Nat.card K ^ (a*y) := by
    apply le_trans _ (Nat.pow_le_pow_right Nat.card_pos hm)
    apply elements_of
    intro t ht
    obtain ⟨v,hv',rfl⟩ := mem_image.mp ht
    exact Submodule.sum_mem L (fun i _ => hF _ ((hv v hv').1 i))
  apply (Nat.pow_le_pow_iff_left hN.ne').mp
  rw [←pow_mul]
  apply le_trans _ (Nat.pow_le_pow_right Nat.card_pos (row_fund hlo hp hy))
  rw [pow_add,pow_add _ _ (a*y)]
  apply hI.trans
  apply Nat.mul_le_mul (Nat.pow_le_pow_left (two_field K) _)
  apply mult_code I ht
  intro U hu hU
  rcases U.eq_empty_or_nonempty with he|⟨v,hv'⟩
  · simp [he]
  let A := rad (total v)
  have h1 (w) (hw : w ∈ U) : A ⊓ supportKernel w = supportKernel w := by
    unfold A
    rw [hU v hv' w hw]
    exact inf_eq_right.mpr (hv w (hu hw)).2.1
  have h2 (w) (hw : w ∈ U) : N*d ≤ cod A + 2*N*(d/8) := by
    unfold A
    rw [hU v hv' w hw]
    exact (hv w (hu hw)).2.2.2
  have h3 : 0 < cod A := by
    have := h2 v hv'
    have h4 : 4*(2*N*(d/8)) ≤ N*d := by
      nlinarith only [Nat.mul_le_mul_left N (show 8*(d/8) ≤ d by omega)]
    omega
  have h4 : cod A ≤ 3*y := (cod_antitone (hv v (hu hv')).2.1).trans
    ((hv v (hu hv')).2.2.1.trans hhi)
  apply read_rows h hd hy h3 h4 (fun w hw => (hv w (hu hw)).1)
  · intro w hw
    rw [h1 w hw]
    exact (hv w (hu hw)).2.2.1.trans hhi
  intro w hw
  rw [h1 w hw]
  exact (hv w (hu hw)).2.2.1.trans (h2 w hw)


end FactorialThreshold
end
