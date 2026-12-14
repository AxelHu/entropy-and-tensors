import LayerPacking.Relative

/-! Width counts cyclic factors of order strictly between the endpoint orders.
A cut can send a factor into both children, but not twice into the same child. -/
namespace LayerPacking
open BiasCompression Submodule
noncomputable section
variable {p : ℕ} {X Y Z W : Type*} [AddCommGroup X] [AddCommGroup Y]
  [AddCommGroup Z] [AddCommGroup W]

def width (p a b : ℕ) (U : Submodule ℤ X) :=
  dropP p (depth p a U) - dropP p (depth p (b-1) U)

variable [Finite X] {U K : Submodule ℤ X} {a t b : ℕ}

lemma width_nonneg (U : Submodule ℤ X) (h : a < b) : 0 ≤ width p a b U :=
  sub_nonneg.mpr (drop_anti (depth_incr U (by omega : a ≤ b-1)))

lemma width_split (U : Submodule ℤ X) (t : ℕ) :
    width p a t U + width p t b U ≤ width p a b U := by
  unfold width
  linarith [drop_anti (p:=p) (depth_incr (p:=p) U (show t-1 ≤ t by omega))]

lemma soc_max (hk : K ≤ U)
    (hc : U ⊓ depth p 1 K ≤ K ⊔ LinearMap.range (p^t • LinearMap.id : X →ₗ[ℤ] X)) :
    soc p U K ≤ soc p (depth p t U) (depth p t K) := by
  let D := (p^t • LinearMap.id : X →ₗ[ℤ] X)
  let A := depth p t U ⊓ depth p 1 (depth p t K)
  have he : depth p 1 (depth p t K) = depth p t (depth p 1 K) := by
    rw [←depth_add,←depth_add,add_comm]
  have h : U ⊓ depth p 1 K ≤ K ⊔ A.map D := by
    intro x hx
    obtain ⟨a,ha,b,⟨y,hy⟩,rfl⟩ := Submodule.mem_sup.mp (hc hx)
    refine Submodule.mem_sup.mpr ⟨a,ha,b,⟨y,?_,hy⟩,rfl⟩
    unfold A;rw [he]
    change D y ∈ U ∧ D y ∈ depth p 1 K
    rw [show D y = b from hy]
    exact ⟨by simpa using U.sub_mem hx.1 (hk ha),
      by simpa using (depth p 1 K).sub_mem hx.2 (show a ∈ depth p 1 K from K.nsmul_mem ha _)⟩
  have hg := rk_ker A K D
  have ho : A ⊓ K.comap D = depth p t K :=
    inf_eq_right.mpr (le_inf (depth_mono hk t) (fun _ hx => (depth p t K).nsmul_mem hx _))
  rw [rk,ho] at hg
  unfold soc cod
  rw [← sub_div,← sub_div]
  apply div_mono_p
  change _ ≤ vol X - vol (depth p t K) - (vol X - vol A)
  linarith [mono h]

lemma carry_socs (ht : t < b) (he : depth p b U ≤ depth p b K) :
    soc p (depth p t U) (depth p t K) + dropP p (depth p (b-1) U) ≤
      dropP p (depth p t K) := by
  have e : depth p 1 (depth p (b-1) U) = depth p b U := by
    rw [←depth_add,show b-1+1=b by omega]
  have h : cod p (depth p (b-1) U) - cod p (depth p b U) ≤
      cod p (depth p t U ⊓ depth p 1 (depth p t K)) - cod p (depth p 1 (depth p t K)) := by
    apply gap_inject _ _ _ _ (b-1-t) inf_le_right
    · rw [←depth_add,←depth_add,show t+(1+(b-1-t))=b by omega]
      exact he
    · intro x hx
      have h' : x ∈ depth p (b-1-t) (depth p t U) := (mem_depth.mp hx.2).1
      rwa [←depth_add,show t+(b-1-t)=b-1 by omega] at h'
  unfold dropP soc
  rw [e];linarith

lemma narrow_child (ht : t < b) (hk : K ≤ U) (he : depth p b U ≤ depth p b K)
    (hm : U ⊓ depth p 1 K ≤ K ⊔ LinearMap.range (p^t • LinearMap.id : X →ₗ[ℤ] X))
    (ha : depth p a U ≤ depth p t K) :
    soc p U K ≤ width p a b U ∧ width p a t K ≤ width p a b U ∧
      width p t b K ≤ width p a b U := by
  have h := (add_le_add_left (soc_max hk hm) _).trans (carry_socs ht he)
  unfold width
  have h₁ := drop_anti (p:=p) ha
  have h₂ := drop_anti (p:=p) (depth_mono (p:=p) hk (b-1))
  have h₃ := drop_anti (p:=p) (depth_incr (p:=p) K (show t-1 ≤ t by omega))
  have h₄ := (drop_gap (p:=p) (depth_mono (p:=p) hk a)).trans (soc_le (p:=p) hk a)
  exact ⟨by linarith,by linarith,by linarith⟩

end
end LayerPacking
