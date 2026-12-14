import LayerPacking.Pack

/-! Coprime pieces, computed in the input groups, without a choice of bases. -/
namespace LayerPacking
open BiasCompression Submodule
noncomputable section
universe u
variable {p : ℕ} {X Y Z : Type u} {W : Type*} [AddCommGroup X] [AddCommGroup Y]
  [AddCommGroup Z] [AddCommGroup W]

variable {a b : ℕ}

def tors (X : Type*) [AddCommGroup X] (a : ℕ) := (a • LinearMap.id : X →ₗ[ℤ] X).ker

lemma mem_tors {x : X} : x ∈ tors X a ↔ a • x = 0 := Iff.rfl

def inside (U : Submodule ℤ X) (a : ℕ) := U.comap (tors X a).subtype

lemma inside_vol (U : Submodule ℤ X) (a : ℕ) :
    vol (inside U a) = vol (U ⊓ tors X a : Submodule ℤ X) := by
  rw [inside,vol_congr (Submodule.equivMapOfInjective (tors X a).subtype
    (tors X a).subtype_injective _).toEquiv,Submodule.map_comap_subtype,inf_comm]

lemma common_zero (h : a.Coprime b) {x : X} (ha : a • x = 0) (hb : b • x = 0) : x = 0 := by
  have e : addOrderOf x = 1 := Nat.eq_one_of_dvd_coprimes h
    (addOrderOf_dvd_iff_nsmul_eq_zero.mpr ha) (addOrderOf_dvd_iff_nsmul_eq_zero.mpr hb)
  simpa using (addOrderOf_dvd_iff_nsmul_eq_zero.mp (show addOrderOf x ∣ 1 by rw [e]))

def Kills (X : Type*) [AddCommGroup X] (n : ℕ) := ∀ x : X, n • x = 0

lemma Kills.flip (h : Kills X (a*b)) : Kills X (b*a) := mul_comm a b ▸ h

def projection (h : Kills X (a*b)) : X →ₗ[ℤ] tors X a :=
  (b • LinearMap.id : X →ₗ[ℤ] X).codRestrict (tors X a) (fun x =>
    mem_tors.mpr (show a • b • x = 0 by rw [←mul_smul];exact h _))

lemma torsion_size [Finite X] (h : a.Coprime b) (hk : Kills X (a*b)) (U : Submodule ℤ X) :
    vol (tors X a) - vol (inside U a) + (vol (tors X b) - vol (inside U b)) ≤ vol X - vol U := by
  have e : tors X a ⊓ tors X b = ⊥ := by
    exact bot_unique fun _ hx => show _ = 0 from
      (common_zero h (mem_tors.mp hx.1) (mem_tors.mp hx.2))
  have h₁ := modulus (tors X a) (tors X b)
  rw [e,vol_bot] at h₁
  have h₂ : vol (tors X a ⊔ tors X b : Submodule ℤ X) ≤ vol X := by
    simpa only [vol_top] using mono (le_top (a:=tors X a ⊔ tors X b))
  let f := (a • LinearMap.id : X →ₗ[ℤ] X)
  have h₃ : U.map f ≤ U ⊓ tors X b := by
    rintro _ ⟨x,hx,rfl⟩
    exact ⟨U.nsmul_mem hx a,mem_tors.mpr (show b • a • x = 0 by
      rw [←mul_smul];exact hk.flip _ )⟩
  have h₄ := BiasCompression.restrict f U
  change vol U = vol (U ⊓ tors X a : Submodule ℤ X) + _ at h₄
  rw [inside_vol,inside_vol]
  linarith [mono h₃]

def part (T : Tri X Y Z W) (n : ℕ) : Tri (tors X n) (tors Y n) (tors Z n) W where
  toFun x := ((T x.val).comp (tors Y n).subtype).compl₂ (tors Z n).subtype
  map_add' := by intros; ext; simp
  map_smul' := by intros; ext; simp

lemma part_box {T : Tri X Y Z W} {U : Submodule ℤ X} {V : Submodule ℤ Y} {L : Submodule ℤ Z}
    (h : BoxZero T U V L) (n : ℕ) : BoxZero (part T n) (inside U n) (inside V n) (inside L n) :=
  fun x hx y hy z hz => h x.val hx y.val hy z.val hz

lemma combine_vol [Finite X] [Finite Y] [Finite Z] (f : X →ₗ[ℤ] Y) (g : X →ₗ[ℤ] Z)
    (U : Submodule ℤ Y) (V : Submodule ℤ Z) :
    vol X - vol (U.comap f ⊓ V.comap g : Submodule ℤ X) ≤
      vol Y - vol U + (vol Z - vol V) := by
  have hk {Y : Type u} [AddCommGroup Y] [Finite Y] (f : X →ₗ[ℤ] Y) (U : Submodule ℤ Y) :
      vol X - vol (U.comap f) ≤ vol Y - vol U := by
    have h := rk_ker ⊤ U f
    rw [vol_top,top_inf_eq,rk] at h
    rw [← h]
    exact sub_le_sub (by simpa only [vol_top] using mono (le_top (a := U ⊔ (⊤ : Submodule ℤ X).map f))) le_rfl
  have h : vol (U.comap f ⊔ V.comap g : Submodule ℤ X) ≤ vol X := by
    simpa only [vol_top] using mono (le_top (a := U.comap f ⊔ V.comap g))
  linarith [modulus (U.comap f) (V.comap g),hk f U,hk g V]

end
end LayerPacking
