import LayerPacking.Depth

/-! An inexpensive cut with prescribed intersection at a given depth. -/
namespace LayerPacking
open BiasCompression Submodule
noncomputable section
variable {p : ℕ} {X Y Z W : Type*} [AddCommGroup X] [AddCommGroup Y]
  [AddCommGroup Z] [AddCommGroup W]

variable [Finite X]

lemma relative_cut (hp : p.Prime) {H U : Submodule ℤ X} (hu : H ≤ U) (t : ℕ) :
    ∃ K : Submodule ℤ X, K ≤ U ∧ H ≤ K ∧ depth p t K = depth p t H ∧
      U ⊓ depth p 1 K ≤ K ⊔ LinearMap.range (p^t • LinearMap.id : X →ₗ[ℤ] X) := by
  classical
  let S := {K : Submodule ℤ X | K ≤ U ∧ H ≤ K ∧ depth p t K = depth p t H}
  haveI : Finite (Submodule ℤ X) :=
    Finite.of_injective (fun K : Submodule ℤ X => (K : Set X)) SetLike.coe_injective
  obtain ⟨K,hK,hmax⟩ := Set.Finite.exists_maximalFor id S (Set.toFinite S) ⟨H, hu, le_rfl, rfl⟩
  change K ≤ U ∧ H ≤ K ∧ depth p t K = depth p t H at hK
  obtain ⟨hU,hH,eK⟩ := hK
  refine ⟨K,hU,hH,eK,?_⟩
  let D := (p^t • LinearMap.id : X →ₗ[ℤ] X)
  intro x hx
  change x ∈ K ⊔ D.range
  have hpx : (p:ℤ) • x ∈ K := by simpa using (mem_depth.mp hx.2)
  by_contra h
  have h' : K ⊔ ℤ ∙ x ∈ S := by
    refine ⟨sup_le hU (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hx.1)),hH.trans le_sup_left, ?_⟩
    rw [← eK]
    apply le_antisymm _ (depth_mono le_sup_left t)
    intro y hy
    obtain ⟨a,ha,b,hb,e⟩ := Submodule.mem_sup.mp (mem_depth.mp hy)
    obtain ⟨k,rfl⟩ := Submodule.mem_span_singleton.mp hb
    by_cases hd : (p:ℤ) ∣ k
    · obtain ⟨v,rfl⟩ := hd
      rw [mem_depth,← e,mul_comm,mul_smul]
      exact K.add_mem ha (K.smul_mem v hpx)
    exfalso
    apply h
    have hm : k • x ∈ K ⊔ D.range :=
      Submodule.mem_sup.mpr ⟨-a,K.neg_mem ha,_,⟨y,rfl⟩,by
        change -a + (p^t) • y = _
        rw [←e,neg_add_cancel_left]⟩
    obtain ⟨u,v,hv⟩ := ((Nat.prime_iff_prime_int.mp hp).coprime_iff_not_dvd).mpr hd
    rw [← one_smul ℤ x, ← hv, add_smul, mul_smul,mul_smul]
    exact (K ⊔ D.range).add_mem ((K ⊔ D.range).smul_mem u ((show K ≤ K ⊔ D.range from le_sup_left) hpx))
      ((K ⊔ D.range).smul_mem v hm)
  have h₁ : K ⊔ ℤ ∙ x ≤ K := hmax h' (show K ≤ K ⊔ ℤ ∙ x from le_sup_left)
  have h₂ : ℤ ∙ x ≤ K ⊔ D.range := (le_sup_right.trans h₁).trans le_sup_left
  exact h (h₂ (Submodule.mem_span_singleton_self _))

lemma choose_cut (hp : p.Prime) (H : Submodule ℤ X) (t : ℕ) :
    ∃ K : Submodule ℤ X, H ≤ K ∧ depth p t K = depth p t H ∧
      depth p 1 K ≤ K ⊔ LinearMap.range (p^t • LinearMap.id : X →ₗ[ℤ] X) := by
  obtain ⟨K,_,h,e,h'⟩ := relative_cut hp (le_top (a:=H)) t
  exact ⟨K,h,e,by simpa using h'⟩

lemma cut_drop (K : Submodule ℤ X) (t : ℕ)
    (hc : depth p 1 K ≤ K ⊔ LinearMap.range (p^t • LinearMap.id : X →ₗ[ℤ] X)) :
    dropP p K ≤ dropP p (depth p t K) := by
  let D := (p^t • LinearMap.id : X →ₗ[ℤ] X)
  let A := depth p (t+1) K
  have he : A = depth p t (depth p 1 K) := by rw [← depth_add,add_comm]
  have h : depth p 1 K ≤ K ⊔ A.map D := by
    intro x hx
    obtain ⟨a,ha,b,⟨y,hy⟩,rfl⟩ := Submodule.mem_sup.mp (hc hx)
    refine Submodule.mem_sup.mpr ⟨a,ha,b,⟨y,?_,hy⟩,rfl⟩
    rw [he]
    change D y ∈ depth p 1 K
    rw [show D y = b from hy]
    simpa using (depth p 1 K).sub_mem hx (show a ∈ depth p 1 K from K.nsmul_mem ha _)
  have hg := rk_ker A K D
  have ho : A ⊓ K.comap D = depth p t K :=
    inf_eq_right.mpr (depth_incr K (Nat.le_succ t))
  rw [rk,ho] at hg
  rw [dropP,dropP, ←depth_add]
  unfold cod
  rw [← sub_div,← sub_div]
  apply div_mono_p
  change _ ≤ vol X - vol (depth p t K) - (vol X - vol A)
  linarith [mono h]

lemma cut_cost (hp : p.Prime) (H : Submodule ℤ X) (t : ℕ) :
    ∃ K : Submodule ℤ X, H ≤ K ∧ depth p t K = depth p t H ∧
      cod p K ≤ cod p (depth p t H) + t * dropP p (depth p t H) := by
  obtain ⟨K,hK,e,h⟩ := choose_cut hp H t
  refine ⟨K,hK,e,?_⟩
  rw [← e]
  linarith [(scales (p:=p) K t).2,
    mul_le_mul_of_nonneg_left (cut_drop K t h) (Nat.cast_nonneg (α:=ℝ) t)]

end
end LayerPacking
