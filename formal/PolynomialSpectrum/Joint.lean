import PolynomialSpectrum.Exponent
import PolynomialSpectrum.Split
import PolynomialSpectrum.Kernels

/-! Adjoining a variable frequency costs just one degree, even over a non-field. -/
noncomputable section
namespace PolynomialSpectrum
open BiasSpectrum Set Filter Topology
open scoped BigOperators Classical Ordinal


variable {A X : Type} [AddCommGroup X] [AddCommGroup A]
  {N d : ℕ} [NeZero N] {P : X → A}

lemma Poly.add {Q : X → A} (hp : Poly d P) (hq : Poly d Q) :
    Poly d (fun x => P x + Q x) := by
  simpa using hp.sub ((poly_const d 0).sub hq)

lemma twist (hp : Poly d P) {χ : AddChar A ℂ} {F : X → ZMod N}
    (h : ∀ x, ZMod.stdAddChar (F x) = χ (P x)) : Poly d F := by
  induction d generalizing F P with
  | zero =>
    rw [Poly] at *
    intro x y
    apply ZMod.injective_stdAddChar
    rw [h,h,hp x y]
  | succ d ih =>
    apply poly_succ.mpr
    intro t
    apply ih (poly_succ.mp hp t)
    intro x
    rw [diff,diff,AddChar.map_sub_eq_div,χ.map_sub_eq_div,h,h]

lemma joint (hp : Poly d P) {F : X × AddChar A ℂ → ZMod N}
    (h : ∀ x χ, ZMod.stdAddChar (F (x,χ)) = χ (P x)) :
    Poly (d+1) F := by
  induction d generalizing F P with
  | zero =>
    rw [Poly] at hp
    apply poly_succ.mpr
    rintro ⟨t,η⟩
    convert poly_const (X:=X × AddChar A ℂ) 0 (F (0,η)) using 1
    funext ⟨x,χ⟩
    change F (x+t,χ+η) - F (x,χ) = F (0,η)
    rw [sub_eq_iff_eq_add]
    apply ZMod.injective_stdAddChar
    rw [AddChar.map_add_eq_mul,h,h,h,AddChar.add_apply,hp (x+t) 0,hp x 0,mul_comm]
  | succ d ih =>
    apply poly_succ.mpr
    rintro ⟨t,η⟩
    let R (p : X × AddChar A ℂ) := F (p.1+t,p.2) - F p
    have hr : Poly (d+1) R := by
      apply ih (poly_succ.mp hp t)
      intro x χ
      simp only [R,diff,AddChar.map_sub_eq_div,h]
    have hs : Poly (d+1) (fun x => F (x,η)) := twist hp (χ:=η) (fun x => h x η)
    convert hr.add (hs.affine (AddMonoidHom.fst X (AddChar A ℂ)) t) using 1
    funext ⟨x,χ⟩
    change F (x+t,χ+η) - F (x,χ) = F (x+t,χ) - F (x,χ) + F (x+t,η)
    have he : F (x+t,χ+η) = F (x+t,χ) + F (x+t,η) := by
      apply ZMod.injective_stdAddChar
      rw [AddChar.map_add_eq_mul,h,h,h,AddChar.add_apply]
    rw [he]
    abel

variable [Fintype X] [Fintype A]

omit [AddCommGroup X] in
lemma by_kernel {Y B : Type} [AddCommGroup Y] [Fintype Y] [AddCommGroup B]
    {F : X × Y → B} (ha : ∀ x a b, F (x,a+b) = F (x,a) + F (x,b)) :
    kernelConstant (law F) := by
  intro χ ψ he
  simp only [law,mean,prod_mean]
  apply Finset.expect_congr rfl
  intro x _
  let φ := packHom (fun y => F (x,y)) (ha x)
  have hχ : χ.compAddMonoidHom φ = 0 ↔ ∀ y, φ y ∈ charKernel χ := by
    exact ⟨fun h y => DFunLike.congr_fun h y,fun h => by ext y;exact h y⟩
  have hψ : ψ.compAddMonoidHom φ = 0 ↔ ∀ y, φ y ∈ charKernel ψ := by
    exact ⟨fun h y => DFunLike.congr_fun h y,fun h => by ext y;exact h y⟩
  change (𝔼 y, χ.compAddMonoidHom φ y) = 𝔼 y, ψ.compAddMonoidHom φ y
  rw [AddChar.expect_eq_ite,AddChar.expect_eq_ite]
  simp only [hχ,hψ,he]

lemma make_joint (hp : Poly d P) (ann : ∀ x, N • P x = 0) :
    ∃ F : X × AddChar A ℂ → ZMod N, Split (d+1) F ∧ (∀ x, F (x,0) = 0) ∧
      law F ZMod.stdAddChar = (mass P : ℂ) := by
  choose F hF using fun p : X × AddChar A ℂ => from_root (N:=N)
    (show p.2 (P p.1) ^ N = 1 by rw [←AddChar.map_nsmul_eq_pow,ann,AddChar.map_zero_eq_one])
  have he (x : X) (χ : AddChar A ℂ) := hF (x,χ)
  refine ⟨F,Split.intro (joint (F:=F) hp he) ?_,?_,?_⟩
  · intro x a b
    apply ZMod.injective_stdAddChar
    rw [AddChar.map_add_eq_mul,he,he,he,AddChar.add_apply]
  · intro x
    apply ZMod.injective_stdAddChar
    rw [he,AddChar.zero_apply,AddChar.map_zero_eq_one]
  rw [law,mean,prod_mean]
  simp only [hF,AddChar.expect_apply_eq_ite]
  simp [mass,Fintype.expect_eq_sum_div_card]

lemma represent_mass (hp : Poly d P) (ann : ∀ x, N • P x = 0) :
    ∃ μ ∈ cloud (d+1) (ZMod N), kernelConstant μ ∧ μ ZMod.stdAddChar = (mass P : ℂ) := by
  obtain ⟨F,hf,hz,he⟩ := make_joint hp ann
  refine ⟨law F,mem_cloud hf.poly,by_kernel ?_,he⟩
  intro x a b
  simpa [slope,hz] using hf.linear_slope x a b

#print axioms represent_mass

end PolynomialSpectrum
