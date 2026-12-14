import LayerPacking.Torsion

/-! Combine coprime tests on the three inputs, before constructing rows. -/
namespace LayerPacking
open BiasCompression Submodule
noncomputable section
universe u
variable {p : ℕ} {X Y Z : Type u} {W : Type*} [AddCommGroup X] [AddCommGroup Y]
  [AddCommGroup Z] [AddCommGroup W]

variable {a b : ℕ}

lemma qtest (U : Submodule ℤ X) {n : ℕ} {x : X} : n • U.mkQ x = 0 ↔ n • x ∈ U := by
  rw [← map_nsmul]
  exact Submodule.Quotient.mk_eq_zero U

lemma test_part {T : Tri X Y Z W} (kx : Kills X (a*b)) (ky : Kills Y (a*b))
    (kz : Kills Z (a*b)) {A : Submodule ℤ (tors X a)} {B : Submodule ℤ (tors Y a)}
    {C : Submodule ℤ (tors Z a)} (e : LayerCriterion.Layers (part T a) A.mkQ B.mkQ C.mkQ)
    {n : ℕ} {x : X} {y : Y} {z : Z} (hx : projection kx (n • x) ∈ A)
    (hy : projection ky (n • y) ∈ B) (hz : projection kz (n • z) ∈ C) :
    b^3 • n • T x y z = 0 := by
  rw [map_nsmul] at hx hy hz
  have ht := e n (projection kx x) (projection ky y) (projection kz z)
    ((qtest A).mpr hx) ((qtest B).mpr hy) ((qtest C).mpr hz)
  change n • T (b • x) (b • y) (b • z) = 0 at ht
  rw [smul_comm (b^3) n,pow_succ,sq,mul_smul,mul_smul]
  simpa only [map_nsmul,LinearMap.smul_apply] using ht

lemma combine [Finite X] [Finite Y] [Finite Z] {T : Tri X Y Z W}
    (h : a.Coprime b) (kx : Kills X (a*b)) (ky : Kills Y (a*b))
    (kz : Kills Z (a*b)) {s t : ℝ} (ha : Packed (part T a) s) (hb : Packed (part T b) t) :
    Packed T (s+t) := by
  obtain ⟨A,B,C,ga,ea⟩ := ha
  obtain ⟨A',B',C',gb,eb⟩ := hb
  refine ⟨A.comap (projection kx) ⊓ A'.comap (projection kx.flip),
    B.comap (projection ky) ⊓ B'.comap (projection ky.flip),
    C.comap (projection kz) ⊓ C'.comap (projection kz.flip),?_,?_⟩
  · unfold size at *
    linarith [combine_vol (projection kx) (projection kx.flip) A A',
      combine_vol (projection ky) (projection ky.flip) B B',
      combine_vol (projection kz) (projection kz.flip) C C']
  · intro n x y z hx hy hz
    have hx := (qtest _ (n:=n) (x:=x)).mp hx
    have hy := (qtest _ (n:=n) (x:=y)).mp hy
    have hz := (qtest _ (n:=n) (x:=z)).mp hz
    exact common_zero (h.symm.pow 3 3)
      (test_part kx ky kz ea (n:=n) (x:=x) (y:=y) (z:=z) hx.1 hy.1 hz.1)
      (test_part kx.flip ky.flip kz.flip eb (n:=n) (x:=x) (y:=y) (z:=z) hx.2 hy.2 hz.2)

end
end LayerPacking
