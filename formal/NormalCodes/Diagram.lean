import NormalCodes.Factor

/-! # Factorisation of the normal quotient diagram in sets -/
namespace NormalCodes
open Subgroup

/-- Bijections that preserve and reflect fibres descend to bijections. -/
theorem descend {A B X Y : Type*} (a : A → X) (b : B → Y)
    (ha : Function.Surjective a) (hb : Function.Surjective b)
    (e : A ≃ B) (h : ∀ x y, b (e x) = b (e y) ↔ a x = a y) :
    ∃ d : X ≃ Y, ∀ x, d (a x) = b (e x) := by
  obtain ⟨s, hs⟩ := ha.hasRightInverse
  let d := fun x => b (e (s x))
  have hd : ∀ x, d (a x) = b (e x) := fun x => (h _ _).mpr (hs (a x))
  have hin : Function.Injective d := by
    intro x y he
    simpa only [hs _] using (h _ _).mp he
  have hsur : Function.Surjective d := by
    intro y
    obtain ⟨x,rfl⟩ := hb.comp e.surjective y
    exact ⟨_,hd x⟩
  exact ⟨Equiv.ofBijective d ⟨hin,hsur⟩,hd⟩

variable {G : Type*} [Group G] {ι : Type*} {p : ι → ℕ}
variable (A : ∀ i, Sylow (p i) G)

/-- The product of the restrictions of a quotient to the Sylow subgroups. -/
abbrev Primary (K : Subgroup G) :=
  ∀ i, (A i).toSubgroup ⧸ K.subgroupOf (A i).toSubgroup

def project (K : Subgroup G) (x : ∀ i, (A i).toSubgroup) : Primary A K :=
  fun i => (x i : (A i).toSubgroup ⧸ K.subgroupOf (A i).toSubgroup)

lemma project_surjective (K : Subgroup G) [K.Normal] : Function.Surjective (project A K) := by
  intro y
  choose x hx using fun i => QuotientGroup.mk'_surjective
    (K.subgroupOf (A i).toSubgroup) (y i)
  exact ⟨x,funext hx⟩

variable {K L : Subgroup G} [K.Normal] [L.Normal]

def forget (h : K ≤ L) : G ⧸ K → G ⧸ L :=
  QuotientGroup.map K L (MonoidHom.id G) h

def forgetPrimary (h : K ≤ L) (x : Primary A K) : Primary A L :=
  fun i => forget (subgroupOf_mono (A i).toSubgroup h) (x i)


/-- The natural isomorphism, spelled out pointwise. -/
theorem Coordinates.diagram {A : ∀ i, Sylow (p i) G} (hc : Coordinates A) :
    ∃ (e : (∀ i, (A i).toSubgroup) ≃ G)
      (d : ∀ K : Subgroup G, K.Normal → (Primary A K ≃ G ⧸ K)),
      (∀ K hK x, d K hK (project A K x) = ↑(e x)) ∧
      ∀ K L hK hL (h : K ≤ L) x, @forget G _ K L hK hL h (d K hK x) =
        d L hL (@forgetPrimary G _ ι p A K L hK hL h x) := by
  obtain ⟨e,he⟩ := hc
  have aux (N : Subgroup G) (hn : N.Normal) := by
    apply descend (project A N) (QuotientGroup.mk' N) (project_surjective A N)
      (QuotientGroup.mk'_surjective N) e
    intro x y
    change (↑(e x) : G ⧸ N) = ↑(e y) ↔ _
    rw [QuotientGroup.eq,he N hn,funext_iff]
    exact forall_congr' fun i =>
      (QuotientGroup.eq (a := x i) (b := y i) (s := N.subgroupOf (A i).toSubgroup)).symm
  choose d hd using aux
  refine ⟨e,d,hd,?_⟩
  intro K L hK hL h x
  obtain ⟨z,rfl⟩ := project_surjective A K x
  rw [hd K hK z]
  exact (hd L hL z).symm

end NormalCodes
