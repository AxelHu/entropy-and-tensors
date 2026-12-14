import LayerCriterion.Channel
import LayerCriterion.Pivot

/-! Peeling a quotient axis, without requiring a section in the input. -/
namespace LayerCriterion
open Submodule BiasCompression
noncomputable section
universe u v w
variable {X Y Z : Type u} [AddCommGroup X] [AddCommGroup Y] [AddCommGroup Z]
  {W : Type w} [AddCommGroup W]
  {A B C : Type v} [AddCommGroup A] [AddCommGroup B] [AddCommGroup C]
  (T : X →ₗ[ℤ] Y →ₗ[ℤ] Z →ₗ[ℤ] W)
  (f : X →ₗ[ℤ] A) (g : Y →ₗ[ℤ] B) (h : Z →ₗ[ℤ] C)

lemma remove [Finite A] (sf : Function.Surjective f) (H : Layers T f g h)
    {n t : ℕ} [NeZero n] (hn : IsPrimePow n) (ht : (t : ZMod n) = 1)
    (ha : ∀ a : A, n • t • a = 0) (hb : ∀ b : B, n • t • b = 0)
    (hc : ∀ c : C, n • t • c = 0)
    (hp : Pivot n A) :
    ∃ (K : Submodule ℤ A) (k : X →ₗ[ℤ] K) (S : X →ₗ[ℤ] Y →ₗ[ℤ] Z →ₗ[ℤ] W),
      Nat.card K < Nat.card A ∧ Function.Surjective k ∧ Layers S k g h ∧
        (Factors S k g h → Factors T f g h) := by
  obtain ⟨π,sur⟩ := hp
  obtain ⟨a,ea⟩ := sur 1
  obtain ⟨x₀,ex⟩ := sf a
  let u := t • x₀
  have pu : π (f u) = 1 := by
    rw [show u = t • x₀ from rfl,map_nsmul,ex,map_nsmul,ea,nsmul_eq_mul,mul_one,ht]
  have nu : n • f u = 0 := by
    unfold u
    rw [map_nsmul]
    exact ha _
  have nv : n • T u = 0 := by
    ext y z
    have e := H (n*t) x₀ y z (by rw [mul_smul];exact ha _) (by rw [mul_smul];exact hb _)
      (by rw [mul_smul];exact hc _)
    simp only [u,map_nsmul,LinearMap.smul_apply,LinearMap.zero_apply]
    rw [mul_smul] at e
    exact e
  let U := (sectionOf (T u) nv).comp π
  let S := T - U.comp f
  let K := π.ker
  let p : A →ₗ[ℤ] K := (LinearMap.id - (sectionOf (f u) nu).comp π).codRestrict K (by
    intro a
    change π (a - sectionOf (f u) nu (π a)) = 0
    rw [map_sub,sec π (f u) nu pu,sub_self])
  let k := p.comp f
  let r := fun x => (π (f x)).val
  have rem (x : X) : f (x - r x • u) = (k x : A) := by
    rw [map_sub,map_nsmul]
    change f x - _ = f x - sectionOf (f u) nu (π (f x))
    rw [← sectionOf_nat (f u) nu, show (r x : ZMod n) = π (f x) from ZMod.natCast_zmod_val _]
  have red (x : X) : S x = T (x - r x • u) := by
    change T x - sectionOf (T u) nv (π (f x)) = _
    rw [map_sub,map_nsmul T (r x) u,← sectionOf_nat (T u) nv,show (r x : ZMod n) = π (f x) from
      ZMod.natCast_zmod_val _]
  refine ⟨K,k,S,?_,?_,?_,?_⟩
  · have card : Nat.card A = Nat.card K * n := by
      rw [π.ker.card_eq_card_quotient_mul_card,Nat.card_congr π.quotKerEquivRange.toEquiv,
        LinearMap.range_eq_top.mpr sur,Nat.card_congr Submodule.topEquiv.toEquiv,Nat.card_zmod]
    rw [card]
    exact lt_mul_of_one_lt_right Nat.card_pos hn.one_lt
  · intro b
    obtain ⟨x,hx⟩ := sf (b : A)
    refine ⟨x,Subtype.ext ?_⟩
    rw [← rem,show r x = 0 by rw [show r x = (π (f x)).val from rfl,hx,
      (show π b = 0 from b.property),ZMod.val_zero],zero_smul,sub_zero,hx]
  · intro d x y z hx hy hz
    rw [red]
    refine H d _ y z ?_ hy hz
    rw [rem]
    exact congrArg K.subtype hx
  · rintro ⟨a',b',c',e⟩
    refine ⟨a'.comp p + U,b',c',fun x y z => ?_⟩
    have es := e x y z
    change T x y z - U (f x) y z = a' (p (f x)) y z + _ + _ at es
    rw [LinearMap.add_apply,LinearMap.comp_apply,LinearMap.add_apply,LinearMap.add_apply]
    rw [sub_eq_iff_eq_add.mp es]
    abel

end
end LayerCriterion
