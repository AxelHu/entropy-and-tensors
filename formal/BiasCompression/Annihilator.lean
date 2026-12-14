import BiasCompression.Axes
import BiasCompression.Compression
import Mathlib.GroupTheory.SpecificGroups.Cyclic.Basic

/-! The dual size bound and the zero-box consequence. -/
namespace BiasCompression
open Finset Submodule
noncomputable section
variable {X Y Z W : Type*} [AddCommGroup X] [AddCommGroup Y] [AddCommGroup Z] [AddCommGroup W]

lemma hom_finite (X W : Type*) [AddCommGroup X] [Finite X] [AddCommGroup W] [Finite W] :
    Finite (X →ₗ[ℤ] W) :=
  Finite.of_injective (fun f : X →ₗ[ℤ] W => ⇑f) (by intro a b h; ext x; exact congrFun h x)

universe u
lemma dual_size (X : Type u) (W : Type*) [AddCommGroup X] [Finite X] [AddCommGroup W] [Finite W]
    [IsAddCyclic W] : Nat.card (X →ₗ[ℤ] W) ≤ Nat.card X := by
  classical
  letI := Fintype.ofFinite W
  suffices ∀ m : ℕ, ∀ (X : Type u) [AddCommGroup X] [Finite X], Nat.card X ≤ m →
      Nat.card (X →ₗ[ℤ] W) ≤ Nat.card X from this (Nat.card X) X le_rfl
  intro m
  induction m using Nat.strong_induction_on with
  | h m ih =>
    intro X _ _ hm
    cases subsingleton_or_nontrivial X with
    | inl h =>
      haveI : Subsingleton (X →ₗ[ℤ] W) :=
        ⟨fun f g => by ext x; rw [h.elim x 0, map_zero, map_zero]⟩
      simp
    | inr h =>
      obtain ⟨n, hn, π, sur, step⟩ := pivot (X:=X)
      have hn' := hn.one_lt
      haveI : NeZero n := ⟨by omega⟩
      obtain ⟨x,hx⟩ := sur 1
      obtain ⟨t,h₁,h₂⟩ := step x hx
      let e := t • x
      let K := π.ker
      have card : Nat.card X = Nat.card K * n := by
        rw [π.ker.card_eq_card_quotient_mul_card,Nat.card_congr π.quotKerEquivRange.toEquiv,
            LinearMap.range_eq_top.mpr sur, Nat.card_congr Submodule.topEquiv.toEquiv,Nat.card_zmod]
      have hk : Nat.card K < Nat.card X := by
        rw [card]
        exact lt_mul_of_one_lt_right Nat.card_pos hn'
      haveI := hom_finite K W
      let S := {w : W // n • w = 0}
      let f (g : X →ₗ[ℤ] W) : (K →ₗ[ℤ] W) × S :=
        ⟨g.comp K.subtype, g e, by rw [← map_nsmul, show n • e = 0 from h₂, map_zero]⟩
      have hf : Function.Injective f := by
        intro g g' eq
        have eq₁ : g.comp K.subtype = g'.comp K.subtype := congrArg Prod.fst eq
        have eq₂ : g e = g' e := congrArg (fun u => u.2.val) eq
        ext y
        let z : K := ⟨y - (π y).val • e, by
          change π (y - (π y).val • e) = 0
          rw [map_sub,map_nsmul,show π e = 1 from h₁,nsmul_eq_mul,
            mul_one,ZMod.natCast_zmod_val,sub_self]⟩
        have hz : g (y - (π y).val • e) = g' (y - (π y).val • e) :=
          LinearMap.congr_fun eq₁ z
        rw [map_sub,map_sub,map_nsmul g (π y).val e,map_nsmul g' (π y).val e,eq₂] at hz
        exact sub_left_inj.mp hz
      have hs : Nat.card S ≤ n := by
        unfold S
        rw [Nat.card_eq_fintype_card,Fintype.card_subtype]
        exact IsAddCyclic.card_nsmul_eq_zero_le (by omega)
      apply (Nat.card_le_card_of_injective f hf).trans
      rw [Nat.card_prod,card]
      exact Nat.mul_le_mul (ih _ (hk.trans_le hm) K le_rfl) hs

def ev (L : Submodule ℤ (Z →ₗ[ℤ] W)) : Z →ₗ[ℤ] L →ₗ[ℤ] W :=
  L.subtype.flip

lemma ev_bound [Finite Z] [Finite W] [IsAddCyclic W] (L : Submodule ℤ (Z →ₗ[ℤ] W)) :
    vol Z - vol (ev L).ker ≤ vol L := by
  haveI := hom_finite Z W
  haveI := hom_finite L W
  rw [split (ev L),add_sub_cancel_left]
  apply Real.log_le_log (pos _)
  exact_mod_cast (Nat.card_le_card_of_injective _ (ev L).range.subtype_injective).trans
    (dual_size L W)

variable [Finite X] [Finite Y] [Finite Z] [Finite W] [IsAddCyclic W]
  (T : X →ₗ[ℤ] Y →ₗ[ℤ] Z →ₗ[ℤ] W)

theorem zero_box :
    ∃ (U : Submodule ℤ X) (V : Submodule ℤ Y) (L : Submodule ℤ Z),
      (∀ x ∈ U, ∀ y ∈ V, ∀ z ∈ L, T x y z = 0) ∧
      vol X - vol U + (vol Y - vol V) + (vol Z - vol L) ≤ 5 * ar T := by
  haveI := hom_finite Z W
  obtain ⟨U,V,L,h,hb⟩ := compression T (fun i : Fin 2 => (i.val:ℤ)) le_rfl (by decide)
  refine ⟨U,V,(ev L).ker, ?_,?_⟩
  · intro x hx y hy z hz
    exact LinearMap.congr_fun (show ev L z = 0 from hz) ⟨T x y,h x hx y hy⟩
  norm_num at hb
  linarith [ev_bound L]

#print axioms zero_box

end
end BiasCompression
