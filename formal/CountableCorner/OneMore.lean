import CountableCorner.Separator
import Mathlib.LinearAlgebra.LinearPMap

/-! Extend maps into supported cyclics over one new generator. -/
namespace CountableCorner
open Submodule Finset
noncomputable section
universe u
variable {R : Type u} [CommRing R] {e : R}

variable {A : Type u} [AddCommGroup A] [Module R A] {x : A}

lemma fixed_cyclic (ex : e • x = x) (y : R ∙ x) : e • y = y := by
  obtain ⟨r,h⟩ := mem_span_singleton.mp y.property
  apply Subtype.ext
  change e • (y : A) = (y : A)
  rw [←h,smul_comm,ex]

namespace RegularOn
variable (h : RegularOn e) (k : Paste R)
include h k

lemma match_scalar (ex : e • x = x) {I : Ideal R} (u : CG I)
    (φ : I →ₗ[R] (R ∙ x)) : ∃ a : R ∙ x, ∀ r : I, φ r = (r : R) • a := by
  obtain ⟨c,hc⟩ := u
  obtain ⟨p,q,d,t⟩ := h.partition c
  have ip (i : ℕ) : p i ∈ I := by
    obtain ⟨a,ha⟩ := d i
    rw [ha,mul_comm]
    exact I.mul_mem_left _ (by rw [←hc];exact subset_span (Set.mem_range_self i))
  let z : ℕ → I := fun i => ⟨p i,ip i⟩
  choose a ha using fun i => mem_span_singleton.mp (φ (z i)).property
  obtain ⟨b,hb⟩ := k p q a
  let v : R ∙ x := ⟨b • x,mem_span_singleton.mpr ⟨b,rfl⟩⟩
  let ψ := (LinearMap.toSpanSingleton R (R ∙ x) v).comp I.subtype
  let J := (φ-ψ).ker.map I.subtype
  have l : Ideal.span (Set.range p) ≤ J := by
    apply Submodule.span_le.mpr
    rintro _ ⟨i,rfl⟩
    refine ⟨z i,LinearMap.mem_ker.mpr (sub_eq_zero.mpr ?_),rfl⟩
    change φ (z i) = p i • v
    have e' : p i • z i = z i := Subtype.ext (q.square _)
    have eq := congrArg φ e'
    rw [map_smul] at eq
    apply Subtype.ext
    change (φ (z i) : A) = p i • b • x
    calc
      _ = p i • (φ (z i) : A) := congrArg Subtype.val eq.symm
      _ = _ := by rw [←ha,←mul_smul,←mul_smul,hb]
  have r : I ≤ Submodule.comap (LinearMap.toSpanSingleton R R e) J := by
    rw [←hc]
    apply Submodule.span_le.mpr
    rintro _ ⟨i,rfl⟩
    change c i * e ∈ J
    rw [mul_comm]
    exact l (t i)
  refine ⟨v,fun s => ?_⟩
  obtain ⟨w,hw,eq⟩ := r s.property
  have g : w = e • s := Subtype.ext (show (w : R) = e * (s : R) from
    (show (w : R) = s.val * e from eq).trans (mul_comm _ _))
  have y := sub_eq_zero.mp (show φ w - ψ w = 0 from hw)
  rw [g,map_smul,map_smul,fixed_cyclic ex,fixed_cyclic ex] at y
  exact y

end RegularOn
end
end CountableCorner
