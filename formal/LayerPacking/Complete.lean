import LayerPacking.Bands
import LayerPacking.Primary

/-! A zero box bounds the exponent of every value; this closes the infinite tail. -/
namespace LayerPacking
open BiasCompression Submodule
noncomputable section
variable {p : ℕ} {X Y Z W : Type*} [AddCommGroup X] [AddCommGroup Y]
  [AddCommGroup Z] [AddCommGroup W]

variable [Finite X] [Finite Y] [Finite Z]
variable {T : Tri X Y Z W} {U : Submodule ℤ X} {V : Submodule ℤ Y} {L : Submodule ℤ Z}

lemma floor_mem (hp : p.Prime) (hX : Primary p X) (U : Submodule ℤ X) (x : X) :
    p^⌊cod p U⌋₊ • x ∈ U := by
  rw [←mem_depth,top_depth_lt hp hX U (Nat.lt_floor_add_one _)]
  exact mem_top

lemma after_budget (hp : p.Prime) (hX : Primary p X) (hY : Primary p Y) (hZ : Primary p Z)
    (hz : BoxZero T U V L) {t : ℕ} (c : cod p U + cod p V + cod p L ≤ t)
    (x : X) (y : Y) (z : Z) : p^t • T x y z = 0 := by
  have h : ⌊cod p U⌋₊ + ⌊cod p V⌋₊ + ⌊cod p L⌋₊ ≤ t := by
    exact_mod_cast (add_le_add (add_le_add (Nat.floor_le (cod_nonneg (p:=p) U))
      (Nat.floor_le (cod_nonneg (p:=p) V))) (Nat.floor_le (cod_nonneg (p:=p) L))).trans c
  obtain ⟨d,hd⟩ := Nat.exists_eq_add_of_le h
  have e : p^(⌊cod p U⌋₊ + ⌊cod p V⌋₊ + ⌊cod p L⌋₊) • T x y z = 0 := by
    rw [show ⌊cod p U⌋₊ + ⌊cod p V⌋₊ + ⌊cod p L⌋₊ = ⌊cod p L⌋₊ + ⌊cod p V⌋₊ + ⌊cod p U⌋₊ by omega]
    simpa only [map_nsmul, LinearMap.smul_apply, pow_add, mul_smul] using
      hz _ (floor_mem hp hX U x) _ (floor_mem hp hY V y) _ (floor_mem hp hZ L z)
  rw [hd,pow_add,mul_comm,mul_smul,e,smul_zero]

theorem packing [Finite W] [IsAddCyclic W] (hp : p.Prime)
    (hX : Primary p X) (hY : Primary p Y) (hZ : Primary p Z)
    (hz : BoxZero T U V L) {d : ℕ} (c : cod p U + cod p V + cod p L ≤ (2:ℝ)^(5*d)) :
    Cover p T (fun _ => True) (384 * (cod p U + cod p V + cod p L) * (4:ℝ)^d) := by
  obtain ⟨u,hu⟩ := integral_cod hp hX U
  obtain ⟨v,hv⟩ := integral_cod hp hY V
  obtain ⟨l,hl⟩ := integral_cod hp hZ L
  let B := u+v+l
  have he : cod p U + cod p V + cod p L = B := by simp [B,hu,hv,hl]
  rw [he] at c ⊢
  have h : B ≤ 2^(5*d) := by exact_mod_cast c
  obtain ⟨A,D,C,h',e⟩ := finite_cover hp hX hz he.le h
  refine ⟨A,D,C,h',?_⟩
  intro t _ x hx y hy z he'
  rcases lt_or_ge t B with ht|ht
  · exact e _ ht _ hx _ hy _ he'
  exact after_budget hp hX hY hZ hz (he.le.trans (by exact_mod_cast ht)) _ _ _

#print axioms packing

end
end LayerPacking
