import LocalTriple.Envelope

/-! # Recovering the original subgroup pair by taking intersections -/
namespace LocalTriple.Env
open Subgroup
variable {K : Type*} [Group K] (J Y Z : Subgroup K)

lemma ga (hy : Y ≤ J) (g : K) : graph Y Z g ∈ A J Y Z ↔ g ∈ Y := by
  refine ⟨fun h => ?_,fun h => keep_add (gl J Y Z (hy h)) ((vb Y Z g).mpr h)⟩
  have H := (kept.mp h (v Y Z)).mpr (Set.mem_insert _ _)
  apply (vb Y Z g).mp
  exact (Set.mem_insert_iff.mp H).resolve_right (by
    rintro ⟨x,_,hx⟩
    change Sum.inl x = (Sum.inr (QuotientGroup.mk (g * 1)) : Ω Y Z) at hx
    cases hx)

lemma gb (hz : Z ≤ J) (g : K) : graph Y Z g ∈ B J Y Z ↔ g ∈ Z := by
  refine ⟨fun h => ?_,fun h => ⟨keep_del (gl J Y Z (hz h)) ((ub Y Z g).mpr h),
    keep_add (gn J Y Z (hz h)) ((ub Y Z g).mpr h)⟩⟩
  have H := (kept.mp h.2 (u Y Z)).mpr (Set.mem_insert _ _)
  apply (ub Y Z g).mp
  exact (Set.mem_insert_iff.mp H).resolve_right (by
    rintro ⟨x,_,hx⟩
    change Sum.inr x = (Sum.inl (QuotientGroup.mk (g * 1)) : Ω Y Z) at hx
    cases hx)

lemma gd (hy : Y ≤ J) (g : K) : graph Y Z g ∈ D J Y Z ↔ g ∈ Y ⊓ Z := by
  refine ⟨fun h => ?_,fun h => keep_add
    (keep_del (gl J Y Z (hy h.1)) ((ub Y Z g).mpr h.2)) ((vb Y Z g).mpr h.1)⟩
  have H := (kept.mp h (v Y Z)).mpr (vw J Y Z)
  have hv : g ∈ Y := (vb Y Z g).mp <| (Set.mem_insert_iff.mp H).resolve_right (by
    rintro ⟨⟨x,_,hx⟩,_⟩
    change Sum.inl x = (Sum.inr (QuotientGroup.mk (g * 1)) : Ω Y Z) at hx
    cases hx)
  refine ⟨hv,(ub Y Z g).mp ?_⟩
  by_contra he
  have hu := (kept.mp (gl J Y Z (hy hv)) _).mpr (ul J Y Z)
  exact uw J Y Z ((kept.mp h _).mp (Set.mem_insert_of_mem _ ⟨hu,he⟩))

lemma intersect (H : Subgroup (G Y Z)) (T : Subgroup K)
    (h : ∀ g : K, graph Y Z g ∈ H ↔ g ∈ T) :
    Nat.card (H ⊓ C Y Z : Subgroup (G Y Z)) = Nat.card T := by
  have e : H ⊓ C Y Z = T.map (graph Y Z) := by
    ext x
    constructor
    · rintro ⟨hx,g,rfl⟩;exact ⟨g,(h _).mp hx,rfl⟩
    · rintro ⟨g,hg,rfl⟩;exact ⟨(h _).mpr hg,g,rfl⟩
  rw [e,card_map_of_injective (graph_inj Y Z)]

end LocalTriple.Env
