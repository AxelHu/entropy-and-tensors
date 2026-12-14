import BiasCompression.Annihilator
import BiasCompression.Row

/-! Prime-power cyclic decomposition with at most
5 log₂(1/ε) summands and a common denominator ≤ ε⁻⁵. -/
namespace BiasCompression
open Submodule
noncomputable section
variable {X Y Z W : Type*} [AddCommGroup X] [AddCommGroup Y] [AddCommGroup Z] [AddCommGroup W]
  (T : X →ₗ[ℤ] Y →ₗ[ℤ] Z →ₗ[ℤ] W)

def rotate : Z →ₗ[ℤ] X →ₗ[ℤ] Y →ₗ[ℤ] W :=
  let f : X →ₗ[ℤ] Z →ₗ[ℤ] Y →ₗ[ℤ] W :=
    { toFun := fun x => (T x).flip
      map_add' := by intros; ext; simp
      map_smul' := by intros; ext; simp }
  f.flip

lemma cyclic_expansion [Finite X] [Finite Y] [Finite Z] (d : ℕ)
    (hd : ∀ x y z, d • T x y z = 0)
    (U : Submodule ℤ X) (V : Submodule ℤ Y) (L : Submodule ℤ Z)
    (zero : ∀ x ∈ U, ∀ y ∈ V, ∀ z ∈ L, T x y z = 0) :
    ∃ (a : List (Row d X (Y →ₗ[ℤ] Z →ₗ[ℤ] W))) (b : List (Row d Y (X →ₗ[ℤ] Z →ₗ[ℤ] W)))
      (c : List (Row d Z (X →ₗ[ℤ] Y →ₗ[ℤ] W))),
      ((a.length:ℝ) + b.length + c.length) * Real.log 2 ≤
        vol X - vol U + (vol Y - vol V) + (vol Z - vol L) ∧
      ∀ x y z, T x y z = expand a x y z + expand b y x z + expand c z x y := by
  obtain ⟨P,a,hp,ea,ca⟩ := one_variable (d:=d) U T (by
    intro x; ext y z; exact hd x y z)
  obtain ⟨Q,b,hq,eb,cb⟩ := one_variable (d:=d) V (T.comp P).flip (by
    intro y; ext x z; exact hd (P x) y z)
  obtain ⟨R,c,hr,ec,cc⟩ := one_variable (d:=d) L (rotate ((T.comp P).compl₂ Q)) (by
    intro z; ext x y; exact hd (P x) (Q y) z)
  refine ⟨a,b,c,by linarith,fun x y z => ?_⟩
  have e₁ : T x y z = T (P x) y z + expand a x y z :=
    LinearMap.congr_fun (LinearMap.congr_fun (ea x) y) z
  have e₂ : T (P x) y z = T (P x) (Q y) z + expand b y x z :=
    LinearMap.congr_fun (LinearMap.congr_fun (eb y) x) z
  have e₃ : T (P x) (Q y) z = T (P x) (Q y) (R z) + expand c z x y :=
    LinearMap.congr_fun (LinearMap.congr_fun (ec z) x) y
  rw [e₁,e₂,e₃,zero _ (hp x) _ (hq y) _ (hr z), zero_add, add_comm,
    add_comm (expand c z x y),add_assoc]

variable [Finite X] [Finite Y] [Finite Z] [Finite W] [IsAddCyclic W]

lemma quotient_size (H : Submodule ℤ X) :
    Real.log (Nat.card (X ⧸ H)) = vol X - vol H := by
  haveI : Finite (X ⧸ H) := Finite.of_surjective _ H.mkQ_surjective
  unfold vol
  rw [H.card_eq_card_quotient_mul_card,Nat.cast_mul,Real.log_mul (pos _).ne' (pos _).ne']
  ring

omit [Finite X] in
lemma ann (H : Submodule ℤ X) (x : X) : Nat.card (X ⧸ H) • x ∈ H := by
  exact (Quotient.mk_eq_zero H).mp (show H.mkQ (Nat.card (X ⧸ H) • x) = 0 from by
    rw [map_nsmul]; exact card_nsmul_eq_zero')

theorem decomposition :
    ∃ (d : ℕ) (a : List (Row d X (Y →ₗ[ℤ] Z →ₗ[ℤ] W))) (b : List (Row d Y (X →ₗ[ℤ] Z →ₗ[ℤ] W)))
      (c : List (Row d Z (X →ₗ[ℤ] Y →ₗ[ℤ] W))),
      0 < d ∧ Real.log d ≤ 5 * ar T ∧
      ((a.length:ℝ) + b.length + c.length) * Real.log 2 ≤ 5 * ar T ∧
      ∀ x y z, T x y z = expand a x y z + expand b y x z + expand c z x y := by
  obtain ⟨U,V,L,h,hc⟩ := zero_box T
  haveI : Finite (X ⧸ U) := Finite.of_surjective _ U.mkQ_surjective
  haveI : Finite (Y ⧸ V) := Finite.of_surjective _ V.mkQ_surjective
  haveI : Finite (Z ⧸ L) := Finite.of_surjective _ L.mkQ_surjective
  let d := Nat.card (X ⧸ U) * Nat.card (Y ⧸ V) * Nat.card (Z ⧸ L)
  have hd (x : X) (y : Y) (z : Z) : d • T x y z = 0 := by
    have eq := h _ (ann U x) _ (ann V y) _ (ann L z)
    simp only [map_nsmul,LinearMap.smul_apply] at eq
    simpa only [d,← mul_smul, Nat.mul_comm,Nat.mul_assoc,Nat.mul_left_comm] using eq
  obtain ⟨a,b,c,h₁,h₂⟩ := cyclic_expansion T d hd U V L h
  refine ⟨d,a,b,c,Nat.mul_pos (Nat.mul_pos Nat.card_pos Nat.card_pos) Nat.card_pos,?_,
    h₁.trans hc,h₂⟩
  simp only [d,Nat.cast_mul]
  rw [Real.log_mul (mul_pos (pos _) (pos _)).ne' (pos _).ne',Real.log_mul (pos _).ne' (pos _).ne',
      quotient_size U,quotient_size V,quotient_size L]
  exact hc

#print axioms decomposition

end
end BiasCompression
