import CatalyticCodes.OddWalk
import Mathlib.Algebra.Group.Subgroup.Basic

/-!
If independent tensor factors separate the labels in the intrinsic
eigenbases, the two kinds of variations form orthogonal direct
summands, necessarily the same at each site.
-/

namespace CatalyticCodes

variable {I A R : Type*} [AddCommGroup A] [AddCommGroup R]

def perp (B : A →+ A →+ R) (S : Set A) : AddSubgroup A where
  carrier := {a | ∀ b ∈ S, B a b = 0}
  zero_mem' := by simp
  add_mem' := by
    intro a b ha hb x hx
    simp [ha x hx,hb x hx]
  neg_mem' := by
    intro a ha x hx
    simp [ha x hx]

theorem dual_side (B : A →+ A →+ R) (inj : Function.Injective B)
    (U V W Z : Set A)
    (src : ∀ x, ∃ u ∈ U, ∃ v ∈ V, u+v=x)
    (dst : ∀ x, ∃ w ∈ W, ∃ z ∈ Z, w+z=x)
    (uz : ∀ u ∈ U, ∀ z ∈ Z, B u z = 0)
    (vw : ∀ v ∈ V, ∀ w ∈ W, B v w = 0) :
    U = (perp B Z : Set A) := by
  apply Set.Subset.antisymm
  · exact fun u hu => uz u hu
  intro a ha
  obtain ⟨u,hu,v,hv,rfl⟩ := src a
  have hv0 : v = 0 := by
    apply inj
    ext x
    obtain ⟨w,hw,z,hz,rfl⟩ := dst x
    have h := ha z hz
    simp [uz u hu z hz] at h
    simp [vw v hv w hw,h]
  simpa [hv0] using hu

theorem factors {n : I → I} {o : I} (walk : OddWalk n o)
    (B : A →+ A →+ R) (inj : Function.Injective B) (symm : ∀ x y, B x y = B y x)
    (U V : I → Set A)
    (cover : ∀ i x, ∃ u ∈ U i, ∃ v ∈ V i, u+v=x)
    (uv : ∀ i, ∀ u ∈ U i, ∀ v ∈ V (n i), B u v = 0)
    (vu : ∀ i, ∀ v ∈ V i, ∀ u ∈ U (n i), B v u = 0) :
    ∃ P Q : AddSubgroup A, (∀ i, U i = P ∧ V i = Q) ∧
      (∀ u ∈ P, ∀ v ∈ Q, B u v = 0) ∧
      (∀ x, ∃ u ∈ P, ∃ v ∈ Q, u+v=x) ∧ ∀ x ∈ P, x ∈ Q → x = 0 := by
  have a (i : I) : U i = (perp B (V (n i)) : Set A) :=
    dual_side B inj _ _ _ _ (cover i) (cover (n i)) (uv i) (vu i)
  have step (i : I) : U (n (n i)) = U i := by
    rw [a i]
    apply dual_side B inj _ _ _ _ (cover (n (n i))) (cover (n i))
    · exact fun u hu v hv => (symm u v).trans (vu (n i) v hv u hu)
    · exact fun v hv u hu => (symm v u).trans (uv (n i) u hu v hv)
  have fixed (i : I) : U i = (perp B (V (n o)) : Set A) :=
    (walk_constant walk U step i).trans (a o)
  have rev (i : I) (x : A) : ∃ v ∈ V i, ∃ u ∈ U i, v+u=x := by
    obtain ⟨u,hu,v,hv,rfl⟩ := cover i x
    exact ⟨v,hv,u,hu,add_comm v u⟩
  have dual (i : I) : V i = (perp B (U o) : Set A) := by
    rw [← walk_constant walk U step (n i)]
    exact dual_side B inj _ _ _ _ (rev i) (rev (n i)) (vu i) (uv i)
  refine ⟨perp B (V (n o)),perp B (U o),fun i => ⟨fixed i,dual i⟩,?_,?_,?_⟩
  · intro u hu v hv
    exact hu v (show v ∈ V (n o) by rw [dual]; exact hv)
  · intro x
    obtain ⟨u,hu,v,hv,he⟩ := cover o x
    rw [fixed] at hu
    rw [dual] at hv
    exact ⟨u,hu,v,hv,he⟩
  · intro x hx hy
    apply inj
    ext y
    obtain ⟨u,hu,v,hv,rfl⟩ := cover o y
    rw [map_add,hy u hu,hx v (by rw [dual,← dual o];exact hv)]
    simp

variable {X Y : Type*}

def first (f : X × Y → A) : Set A :=
  {a | ∃ x z y, f (x,y) - f (z,y) = a}

def second (f : X × Y → A) : Set A :=
  {a | ∃ x y z, f (x,y) - f (x,z) = a}

theorem changes_cover (f : X × Y ≃ A) (a : A) :
    ∃ u ∈ first f, ∃ v ∈ second f, u+v=a := by
  obtain ⟨⟨x,y⟩,h⟩ := f.surjective a
  obtain ⟨⟨o,e⟩,k⟩ := f.surjective 0
  exact ⟨_,⟨x,o,y,rfl⟩,_,⟨o,y,e,rfl⟩,by rw [sub_add_sub_cancel,h,k,sub_zero]⟩

theorem changes_split (f : X × Y → A)
    (P Q : AddSubgroup A) (hp : first f ⊆ P) (hq : second f ⊆ Q)
    (sep : ∀ a ∈ P, a ∈ Q → a=0) (x o : X) (y e : Y) :
    f (x,y) - f (o,e) = (f (x,e) - f (o,e)) + (f (o,y) - f (o,e)) := by
  have a : f (x,y) - f (o,y) - (f (x,e) - f (o,e)) = 0 := by
    apply sep
    · exact P.sub_mem (hp ⟨x,o,y,rfl⟩) (hp ⟨x,o,e,rfl⟩)
    · rw [sub_sub_sub_comm]
      exact Q.sub_mem (hq ⟨x,y,e,rfl⟩) (hq ⟨o,y,e,rfl⟩)
  rw [← sub_eq_zero.mp a,sub_add_sub_cancel]

end CatalyticCodes
