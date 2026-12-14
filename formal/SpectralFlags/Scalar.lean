import SpectralFlags.Layers
import Mathlib.GroupTheory.QuotientGroup.Basic

/-! Cyclic coordinates with controlled divisibility. -/
noncomputable section
namespace SpectralFlags
open scoped Classical
variable {C : Type*} [AddCommGroup C] {p m : ℕ} [NeZero p]

def multiple (ann : ∀ c : C, p^m • c = 0) (c : C) : ZMod (p^m) →+ C :=
  ZMod.lift (p^m) ⟨zmultiplesHom C c,by
    change ((p^m:ℕ):ℤ) • c = 0
    rw [natCast_zsmul,ann]⟩

omit [NeZero p] in
@[simp] lemma multiple_eval (ann : ∀ c : C, p^m • c = 0) (c : C) (z : ℤ) :
    multiple ann c z = z • c := ZMod.lift_coe _ _ _

def scalar (ann : ∀ c : C, p^m • c = 0) (χ : AddChar C ℂ) : C →+ ZMod (p^m) :=
  AddMonoidHom.mk' (fun c => AddChar.zmodAddEquiv.symm
    (χ.compAddMonoidHom (multiple ann c))) (by
      intro a b;rw [← map_add]
      apply congrArg
      apply AddChar.ext
      intro x
      obtain ⟨t,rfl⟩ := ZMod.intCast_surjective x
      simp [smul_add,AddChar.add_apply,AddChar.map_add_eq_mul])

lemma scalar_zero (ann : ∀ c : C, p^m • c = 0) (χ : AddChar C ℂ) (c : C) :
    scalar ann χ c = 0 ↔ χ c = 1 := by
  change AddChar.zmodAddEquiv.symm (χ.compAddMonoidHom (multiple ann c)) = 0 ↔ _
  rw [EmbeddingLike.map_eq_zero_iff]
  constructor
  · intro h
    have t := DFunLike.congr_fun h ((1:ℤ):ZMod (p^m))
    simpa only [AddChar.compAddMonoidHom_apply,multiple_eval,one_smul,AddChar.zero_apply] using t
  · intro h
    apply AddChar.ext
    intro x
    obtain ⟨t,rfl⟩ := ZMod.intCast_surjective x
    rw [AddChar.compAddMonoidHom_apply,multiple_eval,AddChar.zero_apply]
    cases t with
    | ofNat t => simp [AddChar.map_nsmul_eq_pow,h]
    | negSucc t =>
      rw [Int.negSucc_eq,neg_smul,AddChar.map_neg_eq_inv]
      rw [← Nat.cast_add_one,natCast_zsmul,AddChar.map_nsmul_eq_pow,h,one_pow,inv_one]

omit [NeZero p] in
lemma zero_pow_smul (m : ℕ) (c : ZMod (p^m)) : p^m • c = 0 := by
  rw [nsmul_eq_mul,(ZMod.natCast_eq_zero_iff _ _).mpr (dvd_refl _),zero_mul]

lemma divisible (j : ℕ) (x : ZMod (p^m)) :
    (∃ y : ZMod (p^m), p^j • y = x) ↔ p^(m-j) • x = 0 := by
  have hp : 0 < p := Nat.pos_of_ne_zero (NeZero.ne p)
  constructor
  · rintro ⟨y,rfl⟩
    rw [← mul_smul,← pow_add]
    obtain ⟨s,h⟩ := Nat.exists_eq_add_of_le (show m ≤ m-j+j by omega)
    rw [h,pow_add,mul_smul,zero_pow_smul]
  · intro h
    by_cases e : m ≤ j
    · simp [Nat.sub_eq_zero_of_le e] at h
      exact ⟨0,by simp [h]⟩
    have v : p^j ∣ x.val := by
      have d : p^m ∣ p^(m-j)*x.val := by
        rw [← ZMod.natCast_eq_zero_iff,Nat.cast_mul,ZMod.natCast_zmod_val,← nsmul_eq_mul];exact h
      apply Nat.dvd_of_mul_dvd_mul_left (pow_pos hp (m-j))
      rw [← pow_add,Nat.sub_add_cancel (by omega)]
      exact d
    obtain ⟨y,hy⟩ := v
    exact ⟨(y:ZMod (p^m)),by rw [nsmul_eq_mul,← Nat.cast_mul,← hy,ZMod.natCast_zmod_val]⟩

end SpectralFlags
