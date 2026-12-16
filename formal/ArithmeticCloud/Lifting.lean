import ArithmeticCloud.Nets

/-! Lifting from aggregate caps to genuine separated patches. -/
open Finset
namespace ArithmeticCloud
set_option maxHeartbeats 1200000


namespace Packets

variable {C X G B V Y : Type*} [PseudoMetricSpace Y]
  [DecidableEq C] [DecidableEq X] [DecidableEq G] [DecidableEq B] [DecidableEq V] [DecidableEq Y]

noncomputable def incident (D : Finset (C × X × G)) (b : C → G → B) (p : C → X → G → Y)
    (t : C × B) (y : Y) (r : ℝ) :=
  (D.filter fun u => packet b u = t ∧ dist (sample p u) y ≤ r).image (fun u => u.2.1)

theorem lift (D : Finset (C × X × G)) (b : C → G → B) (p : C → X → G → Y)
    (s : C → X → V) (T : Finset (C × V × G × G)) (U : ℕ) {F L m : ℕ} {r : ℝ} (hr : 0 ≤ r)
    (mass : ∀ z ∈ D.image leg, m ≤ (D.filter fun u => leg u = z).card)
    (inv : ∀ t y, (incident D b p t y r).card ≤ F)
    (load : ∀ c v, ((before D c).filter fun x => s c x = v).card ≤ L)
    (cover : ∀ c x g h, (c,x,g) ∈ D → (c,x,h) ∈ D →
       b c g = b c h → dist (p c x g) (p c x h) ≤ 2*r → (c,s c x,g,h) ∈ T) :
    ∃ A : C × B → Finset Y, (∀ t, A t ⊆ outputs D b p t ∧ apart (A t) r) ∧
      (((D.image leg).filter fun z => (A (z.1,b z.1 z.2)).card ≤ U).card*m)^2 ≤
        F*(U*(D.image (packet b)).card) * (L*T.card) := by
  obtain ⟨q,hn,hq⟩ := label_nets D b p hr
  refine ⟨outputs D b q,hn,?_⟩
  apply reject_size D b q s T U mass _ load
  · intro c x g h h1 h2 e f
    apply cover c x g h h1 h2 e
    have l := hq c x g h1
    have m' := hq c x h h2
    rw [← f,dist_comm] at m'
    exact (dist_triangle _ (q c x g) _).trans ((add_le_add l m').trans (le_of_eq (two_mul r).symm))
  · rintro ⟨t,y⟩
    apply le_trans _ (inv t y)
    apply card_le_card
    apply image_mono
    intro u hu
    obtain ⟨h,e⟩ := mem_filter.mp hu
    obtain ⟨e1,e2⟩ := Prod.mk.inj e
    refine mem_filter.mpr ⟨h,e1,?_⟩
    rw [← e2]
    exact hq u.1 u.2.1 u.2.2 h

end Packets

end ArithmeticCloud
