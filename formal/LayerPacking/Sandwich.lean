import LayerPacking.Width
import LayerPacking.Boxes

/-! Interpolate one layer from a pair of valid endpoints. Only two slots need
to be cut, since the third input can absorb the entire multiplier. -/
namespace LayerPacking
open BiasCompression Submodule
noncomputable section
variable {p : ℕ} {X Y Z W : Type*} [AddCommGroup X] [AddCommGroup Y]
  [AddCommGroup Z] [AddCommGroup W]

variable {a t b : ℕ} {U A : Submodule ℤ X} {V B : Submodule ℤ Y} {L C : Submodule ℤ Z}
  {T : Tri X Y Z W}

def Patch (p a t b : ℕ) (U K : Submodule ℤ X) :=
  ∀ x ∈ depth p t K, ∃ y ∈ depth p a U, ∃ z ∈ depth p b U, p^t • x = p^t • y + p^b • z

lemma patch [Finite X] (hp : p.Prime) (U : Submodule ℤ X) (ha : a < t) (ht : t < b) :
    ∃ K : Submodule ℤ X, K ≤ U ∧ cod p K - cod p U ≤ b * width p a b U ∧
      width p a t K ≤ width p a b U ∧ width p t b K ≤ width p a b U ∧ Patch p a t b U K := by
  let H := (depth p a U).map (p^t • LinearMap.id : X →ₗ[ℤ] X) ⊔
    (depth p b U).map (p^b • LinearMap.id : X →ₗ[ℤ] X)
  have hu : H ≤ U := sup_le (by
    rintro _ ⟨x,hx,rfl⟩; exact depth_incr (p:=p) U ha.le hx) (by
    rintro _ ⟨x,hx,rfl⟩;exact hx)
  obtain ⟨K,hk,h,e,hm⟩ := relative_cut hp hu t
  have h₁ : depth p a U ≤ depth p t K := fun x hx => h (Submodule.mem_sup_left ⟨x,hx,rfl⟩)
  have h₂ : depth p b U ≤ depth p b K := fun x hx => h (Submodule.mem_sup_right ⟨x,hx,rfl⟩)
  obtain ⟨h₀,h₃,h₄⟩ := narrow_child ht hk h₂ hm h₁
  refine ⟨K,hk,?_,h₃,h₄,?_⟩
  · have h' := (soc_cost (p:=p) hk b).trans (mul_le_mul_of_nonneg_left h₀ (Nat.cast_nonneg _))
    rwa [inf_eq_left.mpr (show U ≤ depth p b K from
      le_trans (show U ≤ depth p b U from fun _ hx => U.nsmul_mem hx _) h₂)] at h'
  intro x hx
  rw [e] at hx
  obtain ⟨_,⟨y,hy,rfl⟩,_,⟨z,hz,rfl⟩,ee⟩ := Submodule.mem_sup.mp (mem_depth.mp hx)
  exact ⟨y,hy,z,hz,ee.symm⟩

def Valid (p : ℕ) (T : Tri X Y Z W) (U : Submodule ℤ X) (V : Submodule ℤ Y)
    (L : Submodule ℤ Z) (t : ℕ) :=
  ∀ x ∈ depth p t U, ∀ y ∈ depth p t V, ∀ z ∈ depth p t L, p^t • T x y z = 0

lemma Valid.mono (h : Valid p T U V L t) (hx : A ≤ U) (hy : B ≤ V) (hz : C ≤ L) :
    Valid p T A B C t :=
  fun _ ha _ hb _ hc => h _ (depth_mono hx _ ha) _ (depth_mono hy _ hb) _ (depth_mono hz _ hc)

lemma splice (ha : a < t) (ht : t < b) (h₁ : Valid p T U V L a) (h₂ : Valid p T U V L b)
    (hx : Patch p a t b U A) (hy : Patch p a t b V B) (hb : B ≤ V) :
    Valid p T A B L t := by
  intro x ex y ey z ez
  obtain ⟨u,hu,r,hr,e⟩ := hx _ ex
  obtain ⟨v,hv,s,hs,f⟩ := hy _ ey
  have e' := h₂ _ hr _ (depth_incr V ht.le (depth_mono hb _ ey)) _ (depth_incr L ht.le ez)
  have f' := h₂ _ (depth_incr U (ha.trans ht).le hu) _ hs _ (depth_incr L ht.le ez)
  have h : p^(t-a) • z ∈ depth p a L := by
    rw [mem_depth,←mul_smul,←pow_add,Nat.add_sub_cancel' ha.le]; exact ez
  calc
    p^t • T x y z = T (p^t • x) y z := by simp
    _ = p^t • T u y z := by rw [e];simp [e']
    _ = T u (p^t • y) z := by simp
    _ = p^t • T u v z := by rw [f];simp [f']
    _ = p^a • T u v (p^(t-a) • z) := by
      rw [map_nsmul,←mul_smul,←pow_add,Nat.add_sub_cancel' ha.le]
    _ = 0 := h₁ _ hu _ hv _ h

end
end LayerPacking
