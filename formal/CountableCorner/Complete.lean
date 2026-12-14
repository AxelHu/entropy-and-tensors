import CountableCorner.Pointed
import CountableCorner.Assemble
import CountableCorner.Products
import CountableCorner.RegularChart
import CountableCorner.Threshold

/-! The exact countable classification. -/
namespace CountableCorner
open LayerCriterion Submodule PiTensorProduct Cardinal
noncomputable section
universe u
variable {R X A : Type u} [CommRing R] [AddCommGroup X] [Module R X]
    [AddCommGroup A] [Module R A]
    {f : X →ₗ[R] A} {ι : Type} [Finite ι] {W : Type*} [AddCommGroup W] [Module R W]

lemma LocalData.atlas (l : LocalData R) (sf : Function.Surjective f) (pA : CP R A)
    (m : Ideal R) (hm : m.IsMaximal) : ∃ e, Off m e ∧ Nonempty (Atlas (e • f)) := by
  by_cases k : FieldAt m
  · obtain ⟨e,u,g⟩ := shrink l.powers hm l.exceptions (fun n hn => hn.1)
    have d : RegularOn e := by
      apply regular_off _ u.2
      intro n hn en
      by_contra v
      exact en (g n ⟨hn,v,hn.isPrime.one_notMem⟩ (fun w => v (w.symm ▸ k)))
    exact ⟨e,u,d.atlas l.patchable pA sf⟩
  obtain ⟨p,hp,d⟩ := l.principal m hm
  have a : Axis m p := ⟨hm.isPrime,l.powers,l.arithmetic m hm,hp,d⟩
  exact pointed_atlas (l.pointed m hm k) a pA sf

lemma LocalData.repeated (l : LocalData R) (sf : Function.Surjective f)
    (pA : CP R A) {T : Multi R ι X W} (ht : Layer (fun _ => f) T) :
    T ∈ Slices W (fun _ => f) := by
  classical
  let K := (Slices W (fun _ : ι => f)).comap (LinearMap.toSpanSingleton R _ T)
  have z : K = ⊤ := by
    by_contra n
    obtain ⟨m,hm,v⟩ := Ideal.exists_le_maximal K n
    obtain ⟨e,u,⟨b⟩⟩ := l.atlas sf pA m hm
    have a : Layer (fun _ => e • f) (e • T) := by
      intro r x g
      rw [MultilinearMap.smul_apply,←mul_smul]
      apply ht
      intro i
      rw [mul_smul];exact g i
    exact u.1 (v (slices_le (f := fun _ => f) (fun _ x h => by
      rw [LinearMap.smul_apply,h,smul_zero]) (atlas_slices b a)))
  have t : (1:R) • T ∈ Slices W (fun _ => f) := (show (1:R) ∈ K by rw [z];trivial)
  rwa [one_smul] at t

variable {Y B : ι → Type u} [∀ i, AddCommGroup (Y i)] [∀ i, Module R (Y i)]
  [∀ i, AddCommGroup (B i)] [∀ i, Module R (B i)] (g : ∀ i, Y i →ₗ[R] B i)

theorem LocalData.split (l : LocalData R)
    (s : ∀ i, Function.Surjective (g i)) (p : ∀ i, CP R (B i)) : SplitLayers g := by
  let T := lift.symm (gates g).mkQ
  have e : lift T = (gates g).mkQ := LinearEquiv.apply_symm_apply _ _
  have t : Layer g T := (layer_kernel g).mpr (by rw [e,ker_mkQ])
  obtain ⟨d,hd⟩ := slices_factor g (diagonal g
    (l.repeated (onto g s) (cp_pi p) (common_layer g t)))
  exact ⟨d,hd.trans e⟩

theorem countable (R : Type u) [CommRing R] : Test R ℵ₀ ↔ LocalData R := by
  refine ⟨local_data,?_⟩
  intro l X _ _ _ x U k
  exact split_image _ (l.split (fun _ : Bool => U.mkQ) (fun _ => U.mkQ_surjective)
    (fun _ => cp_quotient x _ k))

#print axioms countable
#print axioms LocalData.split

end
end CountableCorner
