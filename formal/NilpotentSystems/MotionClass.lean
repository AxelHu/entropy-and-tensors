import NilpotentSystems.Motion

/-! Commuting with translations is a first difference, so class costs exactly one extra degree. -/
noncomputable section
namespace NilpotentSystems
open Set Filter Subgroup Group
open scoped BigOperators Classical commutatorElement

open PolynomialSpectrum

namespace Motion
variable {d n : ℕ} {X A : Type} [AddCommGroup X] [AddCommGroup A]

def band (n : ℕ) : Subgroup (Motion d X A) where
  carrier := {f | f.base = 0 ∧ Poly n f.value}
  one_mem' := ⟨rfl,poly_const _ _⟩
  mul_mem' := by
    rintro f g ⟨h,hf⟩ ⟨k,hg⟩
    refine ⟨by simp [h,k],?_⟩
    convert hf.add hg using 1
    ext z; simp [h]
  inv_mem' := by
    rintro f ⟨h,hf⟩
    refine ⟨by simp [h],?_⟩
    convert (poly_const n (0:A)).sub hf using 1
    ext z; simp [h]

lemma step_poly {f : X → A} (hf : Poly n f) (a : X) : Poly (n-1) (diff f a) := by
  cases n with
  | zero =>
    rw [Poly] at hf
    convert poly_const (X:=X) 0 (0:A) using 1
    ext x
    rw [diff,hf (x+a) x,sub_self]
  | succ n => exact poly_succ.mp hf a

lemma bound (n : ℕ) :
    lowerCentralSeries (Motion d X A) (n+1) ≤ band (d-(n+1)) := by
  induction n with
  | zero =>
    apply commutator_le.mpr
    intro f _ g _
    refine ⟨base_comm _ _,?_⟩
    rw [value_comm]
    exact (step_poly g.poly _).sub (step_poly f.poly _)
  | succ n ih =>
    apply commutator_le.mpr
    intro f hf g _
    obtain ⟨hb,hp⟩ := ih hf
    refine ⟨base_comm _ _,?_⟩
    rw [value_comm,hb,show diff g.value 0 = (fun _ => 0) by ext;simp [diff],
      show d-(n+1+1)=d-(n+1)-1 by omega]
    exact (poly_const _ _).sub (step_poly hp _)

lemma nilpotent (X A : Type) [AddCommGroup X] [AddCommGroup A] (d : ℕ) :
    lowerCentralSeries (Motion d X A) (d+1) = ⊥ := by
  apply eq_bot_iff.mpr
  apply commutator_le.mpr
  intro f hf g _
  apply mem_bot.mpr
  apply Motion.ext (base_comm _ _)
  rw [value_comm]
  funext z
  rw [value_one,diff,diff]
  cases d with
  | zero =>
    have hp := f.poly
    have hq := g.poly
    rw [Poly] at hp hq
    rw [hp _ z,hq _ z,sub_self,sub_self,sub_self]
  | succ n =>
    obtain ⟨hb,hp⟩ := bound n hf
    rw [Nat.sub_self,Poly] at hp
    rw [hb,add_zero,hp _ z,sub_self,sub_self,sub_self]

#print axioms nilpotent

end Motion

end NilpotentSystems
