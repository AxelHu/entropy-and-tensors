import LayerPacking.Relative

/-! A relative cut prescribing the restriction of a power kernel. -/
namespace SlidingPencil
open LayerPacking
open BiasCompression Submodule
noncomputable section
variable {p : ℕ} {X Y Z W : Type*} [AddCommGroup X] [AddCommGroup Y]
  [AddCommGroup Z] [AddCommGroup W]

def scale (p n : ℕ) : X →ₗ[ℤ] X := p ^ n • LinearMap.id

lemma power_max [Finite X] (hp : p.Prime) {E H U : Submodule ℤ X} (hu : H ≤ U) (d : ℕ) :
    ∃ K : Submodule ℤ X, K ≤ U ∧ H ≤ K ∧ E ⊓ depth p d K = E ⊓ depth p d H ∧
      U ⊓ depth p 1 K ≤ K ⊔ E.map (scale p d) := by
  classical
  let S := {K : Submodule ℤ X | K ≤ U ∧ H ≤ K ∧ E ⊓ depth p d K = E ⊓ depth p d H}
  haveI : Finite (Submodule ℤ X) :=
    Finite.of_injective (fun K : Submodule ℤ X => (K : Set X)) SetLike.coe_injective
  obtain ⟨K,hK,hmax⟩ := Set.Finite.exists_maximalFor id S (Set.toFinite S) ⟨H,hu,le_rfl,rfl⟩
  change K ≤ U ∧ H ≤ K ∧ E ⊓ depth p d K = E ⊓ depth p d H at hK
  obtain ⟨hU,hH,eK⟩ := hK
  refine ⟨K,hU,hH,eK,?_⟩
  let G := E.map (scale p d)
  intro x hx
  change x ∈ K ⊔ G
  have hpx : (p:ℤ) • x ∈ K := by simpa using (mem_depth.mp hx.2)
  by_contra h
  have h' : K ⊔ ℤ ∙ x ∈ S := by
    refine ⟨sup_le hU (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hx.1)),hH.trans le_sup_left, ?_⟩
    rw [← eK]
    apply le_antisymm _ (inf_le_inf_left E (depth_mono le_sup_left d))
    intro y hy
    refine ⟨hy.1,?_⟩
    obtain ⟨a,ha,b,hb,e⟩ := Submodule.mem_sup.mp (mem_depth.mp hy.2)
    obtain ⟨k,rfl⟩ := Submodule.mem_span_singleton.mp hb
    by_cases hd : (p:ℤ) ∣ k
    · obtain ⟨v,rfl⟩ := hd
      change p^d • y ∈ K
      rw [← e,mul_comm,mul_smul]
      exact K.add_mem ha (K.smul_mem v hpx)
    exfalso
    apply h
    have hm : k • x ∈ K ⊔ G :=
      Submodule.mem_sup.mpr ⟨-a,K.neg_mem ha,_,⟨y,hy.1,rfl⟩,by
        change -a + (p^d) • y = _
        rw [←e,neg_add_cancel_left]⟩
    obtain ⟨u,v,hv⟩ := ((Nat.prime_iff_prime_int.mp hp).coprime_iff_not_dvd).mpr hd
    rw [← one_smul ℤ x, ← hv, add_smul, mul_smul,mul_smul]
    exact (K ⊔ G).add_mem ((K ⊔ G).smul_mem u ((show K ≤ K ⊔ G from le_sup_left) hpx))
      ((K ⊔ G).smul_mem v hm)
  have h₁ : K ⊔ ℤ ∙ x ≤ K := hmax h' (show K ≤ K ⊔ ℤ ∙ x from le_sup_left)
  have h₂ : ℤ ∙ x ≤ K ⊔ G := (le_sup_right.trans h₁).trans le_sup_left
  exact h (h₂ (Submodule.mem_span_singleton_self _))

lemma power_budget [Finite X] (hp : p.Prime) {U C E : Submodule ℤ X} {n : ℕ}
    (h₁ : U ≤ C) (h₂ : C ≤ E) (h₃ : E ≤ depth p n U) (h₄ : depth p n ⊥ ≤ C) :
    ∃ K ≤ U, E ⊓ depth p n K ≤ C ∧
      cod p K - cod p U ≤ n * (cod p C - cod p E) := by
  let H := C.map (scale p n)
  have he : H ≤ U := by
    rintro _ ⟨x,hx,rfl⟩
    exact h₃ (h₂ hx)
  obtain ⟨K,hU,hK,k,h⟩ := power_max (E:=E) hp he n
  have e : E ⊓ depth p n H = C := by
    apply le_antisymm _ (le_inf h₂ (show C ≤ depth p n H from fun x hx => ⟨x,hx,rfl⟩))
    intro x hx
    obtain ⟨y,hy,ey⟩ := mem_depth.mp hx.2
    have ha : y-x ∈ C := h₄ (show p^n • (y-x) = 0 by rw [smul_sub,
      show p^n • y = p^n • x from ey,sub_self])
    simpa only [sub_sub_cancel] using C.sub_mem hy ha
  rw [e] at k
  refine ⟨K,hU,k.le,?_⟩
  have h' : soc p U K ≤ cod p C - cod p E := by
    rw [←k,soc,cod,cod,cod,cod,←sub_div,←sub_div]
    apply div_mono_p
    have m := rk_ker E K (scale p n)
    rw [rk] at m
    change _ ≤ vol X - vol (E ⊓ K.comap (scale p n) : Submodule ℤ X) - _
    linarith [mono h]
  have ht : U ≤ depth p n K := fun x hx => hK ⟨x,h₁ hx,rfl⟩
  have hn := soc_cost (p:=p) hU n
  rw [inf_eq_left.mpr ht] at hn
  exact hn.trans (mul_le_mul_of_nonneg_left h' (Nat.cast_nonneg _))

end
end SlidingPencil
