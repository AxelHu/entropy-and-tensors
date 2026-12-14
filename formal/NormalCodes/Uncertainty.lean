import NormalCodes.Sharing

/-! # Perfectness after restriction and quotient -/
namespace NormalCodes.Sharing
open Subgroup

variable {J G : Type*} [Group G] {X : J → Type*} [∀ j, Group (X j)]

def uncertainty (d : J) (u : ∀ j, G →* X j) (S : Set J) : Subgroup (X d) :=
  (⨅ j ∈ S, (u j).ker).map (u d)

lemma mem_uncertainty {d : J} {u : ∀ j, G →* X j} {S : Set J} {z : X d} :
    z ∈ uncertainty d u S ↔ ∃ x : G, (∀ j ∈ S, u j x = 1) ∧ u d x = z := by
  simp only [uncertainty,mem_map,mem_iInf,MonoidHom.mem_ker]

/-- For a uniform subgroup, the possible secret differences over fixed
shares form a single subgroup. Its value tests reconstruction and privacy
without any assumption that the secret alphabet is the full codomain. -/
theorem perfect_iff (d : J) (Γ : Set (Set J)) (u : ∀ j, G →* X j) :
    Perfect d Γ (fun j => u j) ↔ ∀ S : Set J, d ∉ S →
      (S ∈ Γ → uncertainty d u S = ⊥) ∧
      (S ∉ Γ → uncertainty d u S = (u d).range) := by
  constructor
  · intro hp S hd
    constructor
    · intro hq
      apply le_bot_iff.mp
      intro z hz
      obtain ⟨x,hx,rfl⟩ := mem_uncertainty.mp hz
      apply mem_bot.mpr
      exact ((hp _ hd).1 hq x 1 fun j hj =>
        (hx j hj).trans (map_one _).symm).trans (map_one _)
    · intro hu
      refine le_antisymm ?_ ?_
      · intro z hz
        obtain ⟨x,_,rfl⟩ := mem_uncertainty.mp hz
        exact ⟨x,rfl⟩
      · rintro _ ⟨x,rfl⟩
        obtain ⟨z,hz,hz'⟩ := (hp _ hd).2 hu x 1
        exact mem_uncertainty.mpr ⟨z,fun j hj => (hz' j hj).trans (map_one _),hz⟩
  · intro hc S hd
    constructor
    · intro hq x y hxy
      have hz : u d (x⁻¹ * y) ∈ uncertainty d u S := by
        apply mem_uncertainty.mpr
        refine ⟨x⁻¹ * y,fun j hj => ?_,rfl⟩
        rw [map_mul,map_inv,inv_mul_eq_one]
        exact hxy j hj
      rw [(hc _ hd).1 hq,mem_bot,map_mul,map_inv,inv_mul_eq_one] at hz
      exact hz
    · intro hu x y
      have hz : u d (x * y⁻¹) ∈ uncertainty d u S := by
        rw [(hc _ hd).2 hu]
        exact ⟨x * y⁻¹,rfl⟩
      obtain ⟨z,hz',hz''⟩ := mem_uncertainty.mp hz
      refine ⟨z * y,?_,fun j hj => ?_⟩
      · change u d (z * y) = u d x
        rw [map_mul,hz'',map_mul,map_inv,inv_mul_cancel_right]
      · change u j (z * y) = u j y
        rw [map_mul,hz' j hj,one_mul]

/-- Apply both operations at once. For restriction alone take all N
trivial; for quotient alone take H to be the whole input group. -/
def modified (u : ∀ j, G →* X j) (H : Subgroup G) (N : ∀ j, Subgroup (X j))
    [∀ j, (N j).Normal] (j : J) : H →* X j ⧸ N j :=
  (QuotientGroup.mk' (N j)).comp ((u j).comp H.subtype)

theorem modified_uncertainty (d : J) (u : ∀ j, G →* X j) (H : Subgroup G)
    (N : ∀ j, Subgroup (X j)) [∀ j, (N j).Normal] (S : Set J) (z : X d ⧸ N d) :
    z ∈ uncertainty d (modified u H N) S ↔
      ∃ x ∈ H, (∀ j ∈ S, u j x ∈ N j) ∧ (↑(u d x) : X d ⧸ N d) = z := by
  rw [mem_uncertainty]
  constructor
  · rintro ⟨⟨x,hx⟩,he,hz⟩
    exact ⟨x,hx,fun j hj => (QuotientGroup.eq_one_iff _).mp (he j hj),hz⟩
  · rintro ⟨x,hx,he,hz⟩
    exact ⟨⟨x,hx⟩,fun j hj => (QuotientGroup.eq_one_iff _).mpr (he j hj),hz⟩

end NormalCodes.Sharing
