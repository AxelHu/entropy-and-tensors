import ArithmeticCloud.Selection
import Mathlib.Topology.MetricSpace.Basic
import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Powerset

/-! Finite separated subsets and coherent labels for all packets at once. -/
open Finset
namespace ArithmeticCloud
set_option maxHeartbeats 1200000


variable {Y : Type*} [PseudoMetricSpace Y] [DecidableEq Y]

def apart (A : Finset Y) (r : ℝ) : Prop := (A : Set Y).Pairwise fun x y => r < dist x y

omit [DecidableEq Y] in
theorem find_net (A : Finset Y) {r : ℝ} (hr : 0 ≤ r) :
    ∃ Z : Finset Y, Z ⊆ A ∧ apart Z r ∧ ∀ y ∈ A, ∃ z ∈ Z, dist y z ≤ r := by
  classical
  let T := A.powerset.filter fun S => apart S r
  have he : T.Nonempty := ⟨∅,mem_filter.mpr ⟨mem_powerset.mpr (empty_subset _),
    fun x hx => False.elim (by simp at hx)⟩⟩
  obtain ⟨Z,hz,hmax⟩ := exists_max_image T card he
  obtain ⟨hs,ha⟩ := mem_filter.mp hz
  have sub := mem_powerset.mp hs
  refine ⟨Z,sub,ha,?_⟩
  intro y hy
  by_contra! hn
  have hnot : y ∉ Z := by
    intro h
    have := hn y h
    simpa using (lt_of_le_of_lt hr this)
  have ha' : apart (insert y Z) r := by
    rw [apart,coe_insert]
    exact Set.Pairwise.insert ha (fun x hx _ => ⟨hn x hx,by rw [dist_comm]; exact hn x hx⟩)
  have hm := hmax _ (mem_filter.mpr ⟨mem_powerset.mpr (insert_subset hy sub),ha'⟩)
  exact (not_lt_of_ge hm) (card_lt_card (ssubset_insert hnot))

namespace Packets

variable {C X G B : Type*} [DecidableEq C] [DecidableEq B]

theorem label_nets (D : Finset (C × X × G)) (b : C → G → B) (p : C → X → G → Y)
    {r : ℝ} (hr : 0 ≤ r) :
    ∃ q : C → X → G → Y, (∀ t, outputs D b q t ⊆ outputs D b p t ∧ apart (outputs D b q t) r)
      ∧ ∀ c x g, (c,x,g) ∈ D → dist (p c x g) (q c x g) ≤ r := by
  classical
  choose Z hs ha hn using (fun t => find_net (outputs D b p t) hr)
  have h : ∀ c x g, ∃ y, (c,x,g) ∈ D → y ∈ Z (c,b c g) ∧ dist (p c x g) y ≤ r := by
    intro c x g
    by_cases hu : (c,x,g) ∈ D
    · have hy : p c x g ∈ outputs D b p (c,b c g) :=
        mem_image.mpr ⟨(c,x,g),mem_filter.mpr ⟨hu,rfl⟩,rfl⟩
      obtain ⟨y,hm,hd⟩ := hn _ _ hy
      exact ⟨y, fun _ => ⟨hm,hd⟩⟩
    exact ⟨p c x g,fun h' => (hu h').elim⟩
  choose q hq using h
  refine ⟨q,?_,fun c x g h => (hq c x g h).2⟩
  intro t
  have sub : outputs D b q t ⊆ Z t := by
    intro z hz
    obtain ⟨⟨c,x,g⟩,hu,rfl⟩ := mem_image.mp hz
    obtain ⟨h',rfl⟩ := mem_filter.mp hu
    exact (hq c x g h').1
  exact ⟨fun _ h' => hs t (sub h'), Set.Pairwise.mono sub (ha t)⟩

end Packets

end ArithmeticCloud
