import NormalCodes.Blocks

/-! # The independent digit restricted to individual Sylow subgroups -/
namespace NormalCodes
open Subgroup

variable {G : Type*} [Group G] [Finite G] {P H : Subgroup G}

omit [Finite G] in
lemma Split.base (s : Split P H) :
    ∃ e : Digit H (MonoidHom.id G) × H ≃ G, ∀ K : Subgroup G, K.Normal →
      ∀ d d' : Digit H (MonoidHom.id G), ∀ x y : H,
      (e (d,x))⁻¹ * e (d',y) ∈ K ↔ (P ≤ K ∨ d = d') ∧ (x : G)⁻¹ * y ∈ K := by
  haveI := s.normal
  refine s.blocks (MonoidHom.id G) H.subtype Function.injective_id H.subtype_injective ?_ ?_
  · rw [range_subtype, MonoidHom.range_eq_top_of_surjective _ Function.surjective_id, top_inf_eq]
  · intro x
    obtain ⟨u,hu,v,hv,rfl⟩ := mem_sup_of_normal_left.mp (show x ∈ P ⊔ H by
      rw [s.covers]; exact mem_top _)
    exact ⟨⟨v,hv⟩, by simpa using hu⟩

lemma Split.primary (s : Split P H) {p : ℕ} [Fact p.Prime]
    (A : Sylow p G) (B : Sylow p H)
    (hAB : (A : Subgroup G).comap H.subtype = (B : Subgroup H)) :
    ∃ e : Digit H A.toSubgroup.subtype × B.toSubgroup ≃ A.toSubgroup,
      ∀ K : Subgroup G, K.Normal →
        ∀ d d' : Digit H A.toSubgroup.subtype, ∀ x y : B.toSubgroup,
        (e (d,x) : G)⁻¹ * (e (d',y) : G) ∈ K ↔
          (P ≤ K ∨ d = d') ∧ ((x : H) : G)⁻¹ * ((y : H) : G) ∈ K := by
  haveI := s.normal
  refine s.blocks A.toSubgroup.subtype (H.subtype.comp B.toSubgroup.subtype)
    A.toSubgroup.subtype_injective
    (H.subtype_injective.comp B.toSubgroup.subtype_injective) ?_ ?_
  · rw [MonoidHom.range_comp, range_subtype, range_subtype, ← hAB,
      comap_subtype, subgroupOf_map_subtype]
  · let f := QuotientGroup.mk' P
    let g := f.comp H.subtype
    have hg : Function.Surjective g := by
      intro z
      obtain ⟨u,rfl⟩ := QuotientGroup.mk'_surjective P z
      obtain ⟨t,ht,x,hx,rfl⟩ := mem_sup_of_normal_left.mp
        (show u ∈ P ⊔ H by rw [s.covers]; exact mem_top _)
      refine ⟨⟨x,hx⟩, ?_⟩
      change f x = f (t * x)
      have ht' : f t = 1 := (QuotientGroup.eq_one_iff t).mpr ht
      rw [map_mul, ht', one_mul]
    have hsub : (B : Subgroup H).map g ≤ (A : Subgroup G).map f := by
      rintro y ⟨x,hx,rfl⟩
      exact ⟨↑x, show x ∈ (A : Subgroup G).comap H.subtype by rwa [hAB], rfl⟩
    have hrev : (A : Subgroup G).map f ≤ (B : Subgroup H).map g :=
      ((B.mapSurjective hg).is_maximal' (A.isPGroup'.map f) hsub).le
    intro x
    obtain ⟨y,hy,he⟩ := hrev (show f ↑x ∈ (A : Subgroup G).map f from ⟨_,x.2,rfl⟩)
    refine ⟨⟨y,hy⟩, ?_⟩
    rw [← div_eq_mul_inv]
    change (x : G) / (y : G) ∈ P
    exact QuotientGroup.eq_iff_div_mem.mp he.symm

end NormalCodes
