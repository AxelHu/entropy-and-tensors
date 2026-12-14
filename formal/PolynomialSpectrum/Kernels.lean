import PolynomialSpectrum.Arithmetic

/-! Rational Fourier coefficients from finite realizations and equality on equal kernels. -/
noncomputable section
namespace PolynomialSpectrum
open BiasSpectrum Set Filter Topology
open scoped BigOperators Classical Ordinal


variable {A : Type} [AddCommGroup A]

def kernelConstant (μ : Law A) : Prop :=
  ∀ χ ψ, charKernel χ = charKernel ψ → μ χ = μ ψ

lemma kernel_closed (A : Type) [AddCommGroup A] :
    IsClosed {μ : Law A | kernelConstant μ} := by
  simp only [kernelConstant,setOf_forall]
  exact isClosed_iInter fun χ => isClosed_iInter fun ψ => isClosed_iInter fun _ =>
    isClosed_eq (continuous_apply χ) (continuous_apply ψ)

def orth (H : AddSubgroup A) : AddSubgroup (AddChar A ℂ) where
  carrier := {χ | H ≤ charKernel χ}
  zero_mem' := fun _ _ => rfl
  add_mem' := by
    intro χ ψ hχ hψ x hx
    change (χ+ψ) x = 1
    rw [AddChar.add_apply,show χ x = 1 from hχ hx,show ψ x = 1 from hψ hx,one_mul]
  neg_mem' := by
    intro χ h x hx
    exact h (H.neg_mem hx)

variable [Fintype A] {X : Type} [Fintype X]

lemma orth_sum (f : X → A) (H : AddSubgroup A) :
    ∃ q : ℚ, (q:ℂ) = ∑ χ : orth H, law f χ.val := by
  let ψ (x : X) := (AddChar.doubleDualEmb (M:=ℂ) (f x)).compAddMonoidHom (orth H).subtype
  have e : (∑ χ : orth H, law f χ.val) =
      𝔼 x, if ψ x = 0 then (Fintype.card (orth H):ℂ) else 0 := by
    simp only [law,mean]
    rw [←Finset.expect_sum_comm]
    exact Finset.expect_congr rfl fun x _ => AddChar.sum_eq_ite (ψ x)
  rw [e,Fintype.expect_eq_sum_div_card]
  exact ⟨(∑ x, if ψ x = 0 then (Fintype.card (orth H):ℚ) else 0) / Fintype.card X,by simp [apply_ite]⟩

theorem coefficient_rat (f : X → A) (h : kernelConstant (law f)) (χ : AddChar A ℂ) :
    ∃ q : ℚ, (q:ℂ) = law f χ := by
  generalize he : charKernel χ = H
  induction H using WellFoundedGT.induction generalizing χ with
  | _ H ih =>
    let E (ψ : orth H) := charKernel ψ.val = H
    let T := Finset.univ.filter E
    let U := Finset.univ.filter (fun ψ => ¬ E ψ)
    let χ' : orth H := ⟨χ,he.ge⟩
    have hn : T.Nonempty := ⟨χ',Finset.mem_filter.mpr ⟨Finset.mem_univ _,he⟩⟩
    have hu (ψ : orth H) (hψ : ψ ∈ U) : ∃ q : ℚ, (q:ℂ) = law f ψ.val := by
      have hs : H < charKernel ψ.val := lt_of_le_of_ne ψ.property
        (Ne.symm (Finset.mem_filter.mp hψ).2)
      exact ih _ hs _ rfl
    choose! b hb using hu
    have hb' : ((∑ ψ ∈ U, b ψ : ℚ):ℂ) = ∑ ψ ∈ U, law f ψ.val := by
      rw [Rat.cast_sum]
      exact Finset.sum_congr rfl hb
    have ht : (∑ ψ ∈ T, law f ψ.val) = (T.card:ℂ) * law f χ := by
      rw [←nsmul_eq_mul,←Finset.sum_const]
      exact Finset.sum_congr rfl fun ψ hψ => h _ _
        ((show charKernel ψ.val = H from (Finset.mem_filter.mp hψ).2).trans he.symm)
    obtain ⟨a,ha⟩ := orth_sum f H
    have hc : (∑ ψ ∈ T, law f ψ.val) + (∑ ψ ∈ U, law f ψ.val) = (a:ℂ) :=
      (Finset.sum_filter_add_sum_filter_not _ E _).trans ha.symm
    rw [ht,←hb'] at hc
    refine ⟨(a - ∑ ψ ∈ U, b ψ) / T.card,?_⟩
    rw [Rat.cast_div,Rat.cast_sub,Rat.cast_natCast,div_eq_iff
      (Nat.cast_ne_zero.mpr hn.card_pos.ne'),sub_eq_iff_eq_add,mul_comm]
    exact hc.symm

end PolynomialSpectrum
