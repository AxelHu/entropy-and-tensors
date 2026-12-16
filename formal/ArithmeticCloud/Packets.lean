import ArithmeticCloud.Energy

/-! A single global counting inequality for coherent choices of rotation cells and projections. -/
open Finset
namespace ArithmeticCloud
set_option maxHeartbeats 1200000


namespace Packets

variable {C X G B V P : Type*}
  [DecidableEq C] [DecidableEq X] [DecidableEq G] [DecidableEq B] [DecidableEq V] [DecidableEq P]

def packet (b : C → G → B) (u : C × X × G) := (u.1,b u.1 u.2.2)
def sample (p : C → X → G → P) (u : C × X × G) := p u.1 u.2.1 u.2.2
def report (b : C → G → B) (p : C → X → G → P) (u : C × X × G) :=
  (packet b u, sample p u, u.2.1)
def observation (b : C → G → B) (p : C → X → G → P) (u : C × X × G) :=
  (packet b u, sample p u)

def coarse (s : C → X → V) (w : (C × X × G) × (C × X × G)) :=
  (w.1.1,s w.1.1 w.1.2.1,w.1.2.2,w.2.2.2)

def before (D : Finset (C × X × G)) (c : C) := (D.filter fun u => u.1 = c).image (fun u => u.2.1)
def outputs (D : Finset (C × X × G)) (b : C → G → B) (p : C → X → G → P)
    (t : C × B) := (D.filter fun u => packet b u = t).image (sample p)
def parents (D : Finset (C × X × G)) (b : C → G → B) (p : C → X → G → P)
    (z : (C × B) × P) :=
  (D.filter fun u => observation b p u = z).image (fun u => u.2.1)

omit [DecidableEq G] in
theorem report_size
    (D : Finset (C × X × G)) (b : C → G → B) (p : C → X → G → P)
    {U F : ℕ} (small : ∀ t, (outputs D b p t).card ≤ U)
    (inv : ∀ z, (parents D b p z).card ≤ F) :
    (D.image (report b p)).card ≤ F*(U*(D.image (packet b)).card) := by
  have hobs : (D.image (observation b p)).card ≤ U*(D.image (packet b)).card := by
    apply card_le_mul_card_image_of_maps_to (f:=Prod.fst)
    · intro z hz
      obtain ⟨u,hu,rfl⟩ := mem_image.mp hz
      exact mem_image_of_mem _ hu
    intro t _
    apply le_trans _ (small t)
    apply card_le_card_of_injOn Prod.snd
    · intro z hz
      obtain ⟨hx,he⟩ := mem_filter.mp hz
      obtain ⟨u,hu,rfl⟩ := mem_image.mp hx
      exact mem_image.mpr ⟨u, mem_filter.mpr ⟨hu,he⟩,rfl⟩
    intro z hz w hw e
    exact Prod.ext ((mem_filter.mp hz).2.trans (mem_filter.mp hw).2.symm) e
  apply le_trans _ (Nat.mul_le_mul_left F hobs)
  apply card_le_mul_card_image_of_maps_to (f:=fun z => (z.1,z.2.1))
  · intro z hz
    obtain ⟨u,hu,rfl⟩ := mem_image.mp hz
    exact mem_image_of_mem _ hu
  intro t _
  apply le_trans _ (inv t)
  apply card_le_card_of_injOn (fun z => z.2.2)
  · intro z hz
    obtain ⟨hx,he⟩ := mem_filter.mp hz
    obtain ⟨u,hu,rfl⟩ := mem_image.mp hx
    exact mem_image.mpr ⟨u,mem_filter.mpr ⟨hu,he⟩,rfl⟩
  intro z hz w hw e
  have h := Prod.mk.inj ((mem_filter.mp hz).2.trans (mem_filter.mp hw).2.symm)
  exact Prod.ext h.1 (Prod.ext h.2 e)

theorem collision_size (D : Finset (C × X × G)) (b : C → G → B)
    (p : C → X → G → P) (s : C → X → V) (T : Finset (C × V × G × G))
    {L : ℕ} (load : ∀ c v, ((before D c).filter fun x => s c x = v).card ≤ L)
    (cover : ∀ c x g h, (c,x,g) ∈ D → (c,x,h) ∈ D →
       b c g = b c h → p c x g = p c x h → (c,s c x,g,h) ∈ T) :
    (collisions D (report b p)).card ≤ L*T.card := by
  apply card_le_mul_card_image_of_maps_to (f:=coarse s)
  · rintro ⟨⟨c,x,g⟩,⟨d,y,h⟩⟩ hu
    obtain ⟨hw,e⟩ := mem_filter.mp hu
    obtain ⟨h1,h2⟩ := mem_product.mp hw
    simp only [report, packet, sample, Prod.mk.injEq] at e
    obtain ⟨⟨rfl,hg⟩,he,rfl⟩ := e
    exact cover c x g h h1 h2 hg he
  rintro ⟨c,v,g,h⟩ _
  apply le_trans _ (load c v)
  apply card_le_card_of_injOn (fun w => w.1.2.1)
  · intro w hw
    obtain ⟨hu,he⟩ := mem_filter.mp hw
    have hw1 := (mem_product.mp (mem_filter.mp hu).1).1
    simp only [coarse,Prod.mk.injEq] at he
    refine mem_filter.mpr ⟨mem_image.mpr ⟨w.1,mem_filter.mpr ⟨hw1,he.1⟩,rfl⟩,?_⟩
    rw [← he.1]; exact he.2.1
  intro z hz w hw e
  have x := (mem_filter.mp (mem_filter.mp hz).1).2
  have y := (mem_filter.mp (mem_filter.mp hw).1).2
  have a := (mem_filter.mp hz).2.trans (mem_filter.mp hw).2.symm
  simp only [coarse,report,packet,Prod.mk.injEq] at x y a
  exact Prod.ext (Prod.ext a.1 (Prod.ext e a.2.2.1))
    (Prod.ext (x.1.1.symm.trans (a.1.trans y.1.1))
      (Prod.ext (x.2.2.symm.trans (e.trans y.2.2)) a.2.2.2))

theorem budget (D : Finset (C × X × G)) (b : C → G → B) (p : C → X → G → P)
    (s : C → X → V) (T : Finset (C × V × G × G)) {U F L : ℕ}
    (small : ∀ t, (outputs D b p t).card ≤ U) (inv : ∀ z, (parents D b p z).card ≤ F)
    (load : ∀ c v, ((before D c).filter fun x => s c x = v).card ≤ L)
    (cover : ∀ c x g h, (c,x,g) ∈ D → (c,x,h) ∈ D →
       b c g = b c h → p c x g = p c x h → (c,s c x,g,h) ∈ T) :
    D.card^2 ≤ F*(U*(D.image (packet b)).card) * (L*T.card) :=
  (collision_budget _ _).trans (Nat.mul_le_mul (report_size D b p small inv)
    (collision_size D b p s T load cover))

end Packets

end ArithmeticCloud
