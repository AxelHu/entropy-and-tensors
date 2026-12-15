import TolerancePairs.Potential

/-! Two nonadjacent extra labels cannot both destroy separation on their own. -/
noncomputable section
namespace TolerancePairs
open Finset ToleranceTrees
open scoped Classical

variable {V : Type*} [DecidableEq V] {J : Family V}
  {B W : Finset V} {x y u v : V}

def Constant (J : Family V) (W : Finset V) (p : V → ℤ) :=
  ∀ i ∈ W, ∀ j ∈ W, Edge J i j → p i = p j

def Apart (J : Family V) (W : Finset V) (x y : V) :=
  ∃ p : V → ℤ, Constant J W p ∧ p x ≠ p y

lemma constant_face (hj : Closed J) {S : Finset V} (hs : S ∈ J)
    {p : V → ℤ} (hp : Constant J W p)
    {i j : V} (hi : i ∈ S) (hi' : i ∈ W) (hj' : j ∈ S) (hj'' : j ∈ W) :
    p i = p j :=
  hp i hi' j hj'' (hj (insert_subset hi (singleton_subset_iff.mpr hj')) hs)

theorem split_extra (hj : Closed J) (h : Exact J B)
    (hw : W ⊆ B) (he : Apart J W x y)
    (hu : u ∈ B) (hv : v ∈ B) (hv' : v ∉ W) (huv : u ≠ v)
    (h1 : ¬Apart J (insert u W) x y) (h2 : ¬Apart J (insert v W) x y) :
    Edge J u v := by
  by_contra hn
  obtain ⟨p,hp,hne⟩ := he
  let w (i j : V) := if i = v ∨ j = v then (0 : ℤ) else p j - p i
  have z {i j : V} (hi : i ∈ insert v W) (hj' : j ∈ insert v W)
      (hij : Edge J i j) : w i j = 0 := by
    unfold w
    split
    · rfl
    next h =>
      have ht := hp i ((mem_insert.mp hi).resolve_left (fun e => h (.inl e)))
        j ((mem_insert.mp hj').resolve_left (fun e => h (.inr e))) hij
      omega
  have hf : Flat J (insert u (insert v W)) w := by
    intro S hs hS
    by_cases h' : v ∈ S
    · have h'' : u ∉ S := fun e =>
        hn (hj (insert_subset e (singleton_subset_iff.mpr h')) hs)
      have sub : S ⊆ insert v W := fun i hi =>
        (mem_insert.mp (hS hi)).resolve_left (fun e => h'' (e ▸ hi))
      refine ⟨fun _ => 0,?_⟩
      intro i hi j hj'
      simpa using z (sub hi) (sub hj')
        (hj (insert_subset hi (singleton_subset_iff.mpr hj')) hs)
    refine ⟨p,?_⟩
    intro i hi j hj'
    exact if_neg (fun e => h' (e.elim (fun t => t ▸ hi) (fun t => t ▸ hj')))
  obtain ⟨g,hg⟩ := h _ (insert_subset hu (insert_subset hv hw)) w hf
  have hc : Constant J (insert v W) g := by
    intro i hi j hj' h
    have e := hg i (mem_insert_of_mem hi) j (mem_insert_of_mem hj') h
    rw [z hi hj' h] at e
    omega
  have eq : g x = g y := by_contra fun h => h2 ⟨g,hc,h⟩
  apply h1
  refine ⟨fun i => g i - p i,?_,by dsimp only; omega⟩
  intro i hi j hj' h
  have sub := insert_subset_insert u (subset_insert v W)
  have e := hg i (sub hi) j (sub hj') h
  have v' : v ∉ insert u W := fun e => (mem_insert.mp e).elim
    (fun t => huv t.symm) hv'
  have h' : ¬(i = v ∨ j = v) := fun e =>
    v' (e.elim (fun t => t ▸ hi) (fun t => t ▸ hj'))
  rw [show w i j = p j - p i from if_neg h'] at e
  dsimp only
  omega

end TolerancePairs
