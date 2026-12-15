import ToleranceClocks.Build

/-! Pulling a clock back along a partition costs nothing. -/
noncomputable section
namespace ToleranceClocks
open Finset ToleranceTrees
open scoped Classical

variable {V W : Type} [DecidableEq V] [Fintype W]
  {K : Family W} {d : ℕ} {S T : Finset V} {f : W → V}

def liftSet (f : W → V) (S : Finset V) := univ.filter fun x => f x ∈ S

@[simp] lemma lift_mem {u : W} : u ∈ liftSet f S ↔ f u ∈ S := by simp [liftSet]

variable [Fintype V]

def groupBy (f : W → V) (K : Family W) :=
  univ.filter fun S => liftSet f S ∈ K

@[simp] lemma group_mem : S ∈ groupBy f K ↔ liftSet f S ∈ K := by simp [groupBy]

omit [Fintype V] in
lemma lift_mono (f : W → V) : Monotone (liftSet f) :=
  fun _ _ h _ hx => lift_mem.mpr (h (lift_mem.mp hx))

lemma lift_interval [DecidableEq W] (f : W → V) (L U : Finset W) (S : Finset V) :
    (L ⊆ liftSet f S ∧ liftSet f S ⊆ U) ↔
      L.image f ⊆ S ∧ S ⊆ univ.filter (fun i => ∀ x, f x = i → x ∈ U) := by
  constructor
  · rintro ⟨h1,h2⟩
    constructor
    · intro i hi
      obtain ⟨x,hx,rfl⟩ := mem_image.mp hi
      exact lift_mem.mp (h1 hx)
    intro i hi
    exact mem_filter.mpr ⟨mem_univ _,fun x e => h2 (lift_mem.mpr (e.symm ▸ hi))⟩
  rintro ⟨h1,h2⟩
  exact ⟨fun x hx => lift_mem.mpr (h1 (mem_image_of_mem _ hx)),
    fun x hx => (mem_filter.mp (h2 (lift_mem.mp hx))).2 x rfl⟩

theorem diagonal [DecidableEq W] (h : Presented K d) (f : W → V) : Presented (groupBy f K) d := by
  obtain ⟨c,hc⟩ := h
  have hk : Closed (groupBy f K) := by
    intro S T ht hT
    exact group_mem.mpr (hc.closed (lift_mono f ht) (group_mem.mp hT))
  apply build hk (fun S => c.score (liftSet f S)) (c.mono.comp (lift_mono f))
  · intro S hs T he
    exact group_mem.mpr (hc.stable _ (group_mem.mp hs) _ he)
  intro S
  refine ⟨_,_,fun T => (c.read _ _).trans (lift_interval f _ _ T),
    fun hs => card_image_le.trans (hc.cheap _ (group_mem.mp hs)),?_⟩
  exact card_image_le.trans (hc.cost _)

end ToleranceClocks
