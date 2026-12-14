import BiasCompression.Axes

/-! Turn the marked axes into cyclic terms with bounded (indeed
minimal for the given row) prime-power denominators. -/
namespace BiasCompression
noncomputable section
variable {X M : Type*} [AddCommGroup X] [AddCommGroup M] {d : ℕ}

structure Row (d : ℕ) (X M : Type*) [AddCommGroup X] [AddCommGroup M] where
  q : ℕ
  prime : IsPrimePow q
  bound : q ∣ d
  coeff : X →ₗ[ℤ] ZMod q
  value : M
  ord : addOrderOf value = q

def Row.eval (r : Row d X M) (x : X) := (r.coeff x).val • r.value

def expand (s : List (Row d X M)) (x : X) := (s.map fun r => r.eval x).sum

lemma row (a : Axis X) (f : X →ₗ[ℤ] M) (fd : ∀ x, d • f x = 0)
    (h : f a.gen ≠ 0) :
    ∃ r : Row d X M, ∀ x : X, r.eval x = f (a.proj x) := by
  let v := f a.gen
  let q := addOrderOf v
  have hq : q ∣ a.n :=
    addOrderOf_dvd_iff_nsmul_eq_zero.mpr (by unfold v; rw [← map_nsmul,a.kill,map_zero])
  have hp : IsPrimePow q := a.prime.dvd hq (by
    intro he
    have hz : q • v = 0 := addOrderOf_dvd_iff_nsmul_eq_zero.mp dvd_rfl
    rw [he,one_smul] at hz
    exact h hz)
  haveI : NeZero q := ⟨by have := hp.one_lt; omega⟩
  haveI : NeZero a.n := ⟨by have := a.prime.one_lt; omega⟩
  let g := (ZMod.castHom hq (ZMod q)).toAddMonoidHom.toIntLinearMap.comp a.coord
  refine ⟨⟨q,hp,addOrderOf_dvd_iff_nsmul_eq_zero.mpr (fd _),g,v,rfl⟩, fun x => ?_⟩
  rw [Axis.form,map_nsmul]
  change (g x).val • v = (a.coord x).val • v
  have hv : q • v = 0 := addOrderOf_dvd_iff_nsmul_eq_zero.mp dvd_rfl
  rw [← sectionOf_nat v hv, ← sectionOf_nat v hv, ZMod.natCast_zmod_val,
    ZMod.natCast_val]
  rfl

lemma rows_of_axes (s : List (Axis X)) (f : X →ₗ[ℤ] M) (fd : ∀ x, d • f x = 0) :
    ∃ t : List (Row d X M), t.length ≤ s.length ∧ ∀ x, expand t x = f (axes s x) := by
  induction s with
  | nil => exact ⟨[], le_rfl, by simp [axes, expand]⟩
  | cons a s ih =>
    obtain ⟨t,ht,he⟩ := ih
    by_cases h : f a.gen = 0
    · refine ⟨t, ht.trans (by simp), fun x => ?_⟩
      rw [he,show axes (a::s) x = a.proj x + axes s x from rfl,
        map_add,Axis.form,map_nsmul,h,smul_zero,zero_add]
    · obtain ⟨r,hr⟩ := row a f fd h
      refine ⟨r::t, by simpa using ht, fun x => ?_⟩
      change r.eval x + expand t x = f (a.proj x + axes s x)
      rw [hr,he,map_add]

theorem one_variable [Finite X] (H : Submodule ℤ X)
    (f : X →ₗ[ℤ] M) (fd : ∀ x, d • f x = 0) :
    ∃ (P : X →ₗ[ℤ] X) (t : List (Row d X M)), (∀ x, P x ∈ H) ∧
      (∀ x, f x = f (P x) + expand t x) ∧ (t.length : ℝ) * Real.log 2 ≤ vol X - vol H := by
  obtain ⟨P,s,ph,decomp,cost⟩ := mark_axes H
  obtain ⟨t,ht,he⟩ := rows_of_axes s f fd
  refine ⟨P,t,ph,fun x => ?_,le_trans ?_ cost⟩
  · rw [he,← map_add]
    exact congrArg f (decomp x)
  · exact mul_le_mul_of_nonneg_right (by exact_mod_cast ht)
      (Real.log_nonneg (by norm_num))

#print axioms one_variable

end
end BiasCompression
