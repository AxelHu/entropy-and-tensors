import PolynomialSpectrum.Cloud
import PolynomialSpectrum.Round

/-! Uniformizing along a subgroup converts fiberwise information into a finite readout. -/
noncomputable section
namespace PolynomialSpectrum
open BiasSpectrum Set Filter Topology
open scoped BigOperators Classical Ordinal


variable {d : ℕ} {A B X : Type} [AddCommGroup A] [AddCommGroup B]
  [AddCommGroup X] [Fintype X] [Fintype A] [Fintype B]

omit [Fintype X] [Fintype A] in
lemma poly_additive (d : ℕ) (φ : X →+ A) : Poly (d+1) φ := by
  apply poly_succ.mpr
  intro h
  convert poly_const (X:=X) d (φ h) using 1
  funext x
  simp [diff]

def smooth (H : AddSubgroup A) (μ : Law A) : Law A :=
  μ * law H.subtype

lemma smooth_continuous (H : AddSubgroup A) : Continuous (smooth H) :=
  continuous_id.mul continuous_const

lemma smooth_eq (H : AddSubgroup A) {μ : Law A} (h : H ≤ stabilizer μ) :
    smooth H μ = μ := by
  funext χ
  rw [smooth,Pi.mul_apply]
  have e : law H.subtype χ = if χ.compAddMonoidHom H.subtype = 0 then 1 else 0 :=
    AddChar.expect_eq_ite (χ.compAddMonoidHom H.subtype)
  by_cases hc : μ χ = 0
  · rw [hc,zero_mul]
  have hχ : χ.compAddMonoidHom H.subtype = 0 := by
    ext x
    exact h x.property χ hc
  rw [e,if_pos hχ,mul_one]

omit [AddCommGroup X] in
lemma smooth_congr (H : AddSubgroup A) {P Q : X → A} (he : ∀ x, P x - Q x ∈ H) :
    smooth H (law P) = smooth H (law Q) := by
  funext χ
  have e : law H.subtype χ = if χ.compAddMonoidHom H.subtype = 0 then 1 else 0 :=
    AddChar.expect_eq_ite (χ.compAddMonoidHom H.subtype)
  simp only [smooth,Pi.mul_apply,e]
  split
  next h =>
    have hχ (x : X) : χ (P x) = χ (Q x) := by
      have ht : χ (P x - Q x) = 1 := DFunLike.congr_fun h ⟨_,he x⟩
      rw [←sub_add_cancel (P x) (Q x),χ.map_add_eq_mul,ht,one_mul]
    simp [law,mean,hχ]
  next => simp

lemma read_mod (H : AddSubgroup A) {P : X → A} {Q : X → B}
    (hq : Poly (d+1) Q) (he : ∀ x y, Q x = Q y → P x - P y ∈ H) :
    smooth H (law P) ∈ reads (d+1) A (B × H) := by
  let θ (b : B) : A := if h : ∃ x, Q x = b then P h.choose else 0
  have ha (x : X) : P x - θ (Q x) ∈ H := by
    have ht : ∃ y, Q y = Q x := ⟨x,rfl⟩
    rw [show θ (Q x) = P ht.choose by simp [θ,ht]]
    exact he _ _ ht.choose_spec.symm
  let Q' (w : X × H) := (Q w.1,w.2)
  let θ' (v : B × H) := θ v.1 + v.2.val
  have hq' : Poly (d+1) Q' := (hq.pull (AddMonoidHom.fst X H)).pair
    (poly_additive d (AddMonoidHom.snd X H))
  have e : smooth H (law P) = law (θ' ∘ Q') :=
    (smooth_congr H (P:=P) (Q:=θ ∘ Q) ha).trans (law_product (θ ∘ Q) H.subtype).symm
  rw [e]
  exact mem_reads θ' hq'

end PolynomialSpectrum
