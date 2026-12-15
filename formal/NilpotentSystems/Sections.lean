import NilpotentSystems.MotionClass

/-! A polynomial graph supplies two injective sections; one right-coset comparison reads its zeros. -/
noncomputable section
namespace NilpotentSystems
open Set Filter Subgroup Group
open scoped BigOperators Classical commutatorElement

open PolynomialSpectrum

namespace Motion
variable {d : ℕ} {X A : Type} [AddCommGroup X] [AddCommGroup A]

def gauge (d : ℕ) (X A : Type) [AddCommGroup X] [AddCommGroup A] :
    Subgroup (Motion d X A) where
  carrier := {f | f.base = 0 ∧ f.value 0 = 0}
  one_mem' := ⟨rfl,rfl⟩
  mul_mem' := by
    rintro f g ⟨h,hf⟩ ⟨k,hg⟩
    exact ⟨by simp [h,k],by simp [h,hf,hg]⟩
  inv_mem' := by
    rintro f ⟨h,hf⟩
    exact ⟨by simp [h],by simp [h,hf]⟩

lemma compare {f g : Motion d X A} (h : f.base = g.base) :
    f*g⁻¹ ∈ gauge d X A ↔ f.value 0 = g.value 0 := by
  change (f*g⁻¹).base = 0 ∧ (f*g⁻¹).value 0 = 0 ↔ _
  simp [h,←sub_eq_add_neg,sub_eq_zero]

def track {P : X → A} (hp : Poly (d+1) P) : Multiplicative X →* Motion d X A :=
  MonoidHom.mk' (fun x => ⟨x.toAdd,diff P x.toAdd,poly_succ.mp hp _⟩) (by
    intro x y
    refine Motion.ext rfl ?_
    funext z
    simp only [value_mul,show (x*y).toAdd=x.toAdd+y.toAdd from rfl,diff,add_assoc]
    abel)

lemma track_inj {P : X → A} (hp : Poly (d+1) P) : Function.Injective (track hp) := by
  intro x y h
  exact Multiplicative.toAdd.injective (congrArg base h)

def adjust (d : ℕ) (X : Type) [AddCommGroup X] (a : A) : Motion d X A :=
  ⟨0,fun _ => a,poly_const _ _⟩

lemma detects {P : X → A} (hp : Poly (d+1) P) (x : Multiplicative X) :
    track hp x * (adjust d X (-P 0) * track (poly_const (d+1) (0:A)) x)⁻¹ ∈
      gauge d X A ↔ P x.toAdd = 0 := by
  rw [compare (by change x.toAdd = 0 + x.toAdd;rw [zero_add])]
  change P (0+x.toAdd) - P 0 = -P 0 + (0-0) ↔ _
  simp [sub_eq_add_neg]

lemma metabelian (d : ℕ) (X A : Type) [AddCommGroup X] [AddCommGroup A] :
    ⁅lowerCentralSeries (Motion d X A) 1,lowerCentralSeries (Motion d X A) 1⁆ = ⊥ := by
  apply eq_bot_iff.mpr
  apply commutator_le.mpr
  intro f hf g hg
  apply mem_bot.mpr
  apply Motion.ext (base_comm _ _)
  rw [value_comm,(bound 0 hf).1,(bound 0 hg).1]
  ext x
  simp [diff]

end Motion

end NilpotentSystems
