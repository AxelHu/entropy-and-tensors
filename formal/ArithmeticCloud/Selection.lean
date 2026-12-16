import ArithmeticCloud.Packets

/-! Global count of bad centres. In particular, no coordinate-wise pruning is required inside a selected packet. -/
open Finset
namespace ArithmeticCloud
set_option maxHeartbeats 1200000


namespace Packets

variable {C X G B V P : Type*}
  [DecidableEq C] [DecidableEq X] [DecidableEq G] [DecidableEq B] [DecidableEq V] [DecidableEq P]

def leg (u : C × X × G) := (u.1,u.2.2)
def bad (D : Finset (C × X × G)) (b : C → G → B) (p : C → X → G → P) (U : ℕ) :=
  (D.image leg).filter fun z => (outputs D b p (z.1,b z.1 z.2)).card ≤ U

theorem reject_size (D : Finset (C × X × G)) (b : C → G → B) (p : C → X → G → P)
    (s : C → X → V) (T : Finset (C × V × G × G)) (U : ℕ) {F L m : ℕ}
    (mass : ∀ z ∈ D.image leg, m ≤ (D.filter fun u => leg u = z).card)
    (inv : ∀ z, (parents D b p z).card ≤ F)
    (load : ∀ c v, ((before D c).filter fun x => s c x = v).card ≤ L)
    (cover : ∀ c x g h, (c,x,g) ∈ D → (c,x,h) ∈ D →
       b c g = b c h → p c x g = p c x h → (c,s c x,g,h) ∈ T) :
    ((bad D b p U).card*m)^2 ≤ F*(U*(D.image (packet b)).card) * (L*T.card) := by
  let R := D.filter fun u => leg u ∈ bad D b p U
  have sr : R ⊆ D := filter_subset _ _
  have lo : (bad D b p U).card*m ≤ R.card := by
    apply lower_fibres (f:=leg)
    intro z hz
    apply (mass z (mem_filter.mp hz).1).trans
    apply card_le_card
    intro u hu
    obtain ⟨h,e⟩ := mem_filter.mp hu
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨h, e.symm ▸ hz⟩, e⟩
  have ho : ∀ t, (outputs R b p t).card ≤ U := by
    intro t
    by_cases has : (R.filter fun u => packet b u = t).Nonempty
    · obtain ⟨u,hu⟩ := has
      obtain ⟨hr,rfl⟩ := mem_filter.mp hu
      have h : (outputs D b p (packet b u)).card ≤ U :=
        (mem_filter.mp (mem_filter.mp hr).2).2
      exact (card_le_card (image_mono _ (filter_subset_filter _ sr))).trans h
    · rw [outputs,not_nonempty_iff_eq_empty.mp has]
      simp
  have hi : ∀ z, (parents R b p z).card ≤ F := fun z =>
    (card_le_card (image_mono _ (filter_subset_filter _ sr))).trans (inv z)
  have hl : ∀ c v, ((before R c).filter fun x => s c x = v).card ≤ L := fun c v =>
    (card_le_card (filter_subset_filter _ (image_mono _ (filter_subset_filter _ sr)))).trans (load c v)
  have hc : ∀ c x g h, (c,x,g) ∈ R → (c,x,h) ∈ R →
       b c g = b c h → p c x g = p c x h → (c,s c x,g,h) ∈ T :=
    fun c x g h hu hv => cover c x g h (sr hu) (sr hv)
  have h := budget R b p s T ho hi hl hc
  apply (Nat.pow_le_pow_left lo 2).trans
  apply h.trans
  exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _
    (card_le_card (image_mono _ sr))))

end Packets

end ArithmeticCloud
