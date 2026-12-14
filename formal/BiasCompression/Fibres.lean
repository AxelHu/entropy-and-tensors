import BiasCompression.Length

/-! A log-sum estimate on the zero set of a bilinear map. No
character on the coefficient ring is needed. -/
namespace BiasCompression
open Finset Submodule
noncomputable section
variable {R M N : Type*} [CommRing R] [AddCommGroup M] [Module R M]
  [AddCommGroup N] [Module R N]
variable {X : Type*} [AddCommGroup X] [Module R X]
  (B : X →ₗ[R] M →ₗ[R] N)

def zeros := {z : X × M // B z.1 z.2 = 0}
def ar := vol X + vol M - vol (zeros B)

instance : Nonempty (zeros B) := ⟨⟨(0,0),by simp⟩⟩

instance [Finite X] [Finite M] : Finite (zeros B) := by unfold zeros; infer_instance

def rows : (Σ x, LinearMap.ker (B x)) ≃ zeros B where
  toFun z := ⟨(z.1,z.2.val),z.2.property⟩
  invFun z := ⟨z.val.1,⟨z.val.2,z.property⟩⟩
  left_inv _ := rfl
  right_inv _ := rfl

def swap : zeros B ≃ zeros B.flip where
  toFun z := ⟨(z.val.2,z.val.1),z.property⟩
  invFun z := ⟨(z.val.2,z.val.1),z.property⟩
  left_inv _ := rfl
  right_inv _ := rfl

lemma ar_flip : ar B.flip = ar B := by
  rw [ar,ar,← vol_congr (swap B),add_comm]

lemma ar_log [Finite M] [Finite X] :
    ar B = Real.log (((Nat.card X : ℝ)*Nat.card M) / Nat.card (zeros B)) := by
  rw [Real.log_div (mul_pos (pos X) (pos M)).ne' (pos _).ne',
    Real.log_mul (pos _).ne' (pos _).ne']; rfl

lemma log_sum {ι : Type*} [Fintype ι] (f : ι → ℝ) (p : ∀ i, 0 < f i)
    (C : ℝ) (pc : 0 < C) (mean : ∑ i, f i = Fintype.card ι * C) :
    ∑ i, Real.log (f i) ≤ Fintype.card ι * Real.log C := by
  have h := sum_le_sum (s:=univ) fun (i : ι) _ =>
    Real.log_le_sub_one_of_pos (div_pos (p i) pc)
  simp only [Real.log_mul (p _).ne' (inv_ne_zero pc.ne'),Real.log_inv,sum_add_distrib,sum_sub_distrib,sum_const,card_univ,
    nsmul_eq_mul,div_eq_mul_inv,← sum_mul,mean,mul_assoc,mul_inv_cancel₀ pc.ne',mul_one] at h
  linarith

variable [Fintype X] [Finite M] [Finite N] [Fintype (zeros B)]

lemma row_bound :
    ∑ z : zeros B, vol (B z.val.1).range ≤ Fintype.card (zeros B) * ar B := by
  let f (z : zeros B) := (Nat.card (B z.val.1).range : ℝ)
  let C : ℝ := ((Nat.card X : ℝ)*Nat.card M) / Nat.card (zeros B)
  have h : ∑ z, f z = Fintype.card (zeros B) * C := by
    letI (x : X) := Fintype.ofFinite (LinearMap.ker (B x))
    rw [← Equiv.sum_comp (rows B),Fintype.sum_sigma]
    have h1 (x : X) :
        ∑ y : LinearMap.ker (B x), f (rows B ⟨x,y⟩) = (Nat.card M:ℝ) := by
      change ∑ _ : LinearMap.ker (B x), (Nat.card (B x).range : ℝ) = _
      rw [sum_const,card_univ,nsmul_eq_mul,← Nat.card_eq_fintype_card,← Nat.cast_mul]
      congr 1
      rw [Submodule.card_eq_card_quotient_mul_card (LinearMap.ker (B x)),
        Nat.card_congr (B x).quotKerEquivRange.toEquiv]
    simp_rw [h1]
    rw [sum_const,card_univ,nsmul_eq_mul,← Nat.card_eq_fintype_card,
      ← Nat.card_eq_fintype_card]
    exact (mul_div_cancel₀ _ (pos _).ne').symm
  rw [ar_log]; exact log_sum f (fun _ => pos _) C (div_pos (mul_pos (pos _) (pos _)) (pos _)) h

end
end BiasCompression
