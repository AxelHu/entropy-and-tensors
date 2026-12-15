import AffineEmbeddings.Reveal
import AffineEmbeddings.WordCount

/-! A finite separated subfamily covering at the same scale, and a transfer of separated labels. -/

noncomputable section
namespace AffineEmbeddings
open Finset
open scoped Classical

open AdditiveGrowth

variable {E : Type*} [NormedAddCommGroup E] {S : Finset E} {r : ℝ}

lemma separated_insert (h : separated S r) {x : E} (hx : ∀ y ∈ S, r ≤ dist x y) :
    separated (insert x S) r := by
  intro a ha b hb hn
  rcases mem_insert.mp ha with rfl|haS <;> rcases mem_insert.mp hb with rfl|hbS
  · exact (hn rfl).elim
  · exact hx b hbS
  · rw [dist_comm]; exact hx a haS
  exact h _ haS _ hbS hn

lemma can_mesh (S : Finset E) (r : ℝ) (hr : 0 ≤ r) :
    ∃ B : Finset E, B ⊆ S ∧ separated B r ∧ closeTo S B r := by
  let F := S.powerset.filter (fun U => separated U r)
  have hn : F.Nonempty := ⟨∅,mem_filter.mpr ⟨mem_powerset.mpr (empty_subset _),
    fun _ h => (notMem_empty _ h).elim⟩⟩
  obtain ⟨B,hB,hm⟩ := F.exists_max_image card hn
  obtain ⟨hb,hs⟩ := mem_filter.mp hB
  refine ⟨B,mem_powerset.mp hb,hs,?_⟩
  intro x hx
  by_contra! he
  have hx' : x ∉ B := fun hh => (he x hh).not_ge (by rwa [dist_self])
  have hsub := insert_subset hx (mem_powerset.mp hb)
  have hm' := hm (insert x B) (mem_filter.mpr ⟨mem_powerset.mpr hsub,
    separated_insert hs (fun y hy => (he y hy).le)⟩)
  rw [card_insert_of_notMem hx'] at hm'
  omega

def mesh (S : Finset E) (r : ℝ) := (can_mesh S |r| (abs_nonneg _)).choose

lemma mesh_spec (S : Finset E) {r : ℝ} (hr : 0 ≤ r) :
    mesh S r ⊆ S ∧ separated (mesh S r) r ∧ closeTo S (mesh S r) r := by
  unfold mesh
  simpa only [abs_of_nonneg hr] using (can_mesh S |r| (abs_nonneg _)).choose_spec

lemma mesh_ne (h : S.Nonempty) (hr : 0 ≤ r) : (mesh S r).Nonempty := by
  obtain ⟨x,hx⟩ := h
  obtain ⟨y,hy,_⟩ := (mesh_spec S hr).2.2 _ hx
  exact ⟨y,hy⟩

def snap (S : Finset E) (r : ℝ) (x : E) : E :=
  if h : 0 ≤ r ∧ x ∈ S then ((mesh_spec S h.1).2.2 x h.2).choose else x

lemma snap_spec {x : E} (h : x ∈ S) (hr : 0 ≤ r) :
    snap S r x ∈ mesh S r ∧ dist x (snap S r x) ≤ r := by
  rw [snap,dif_pos ⟨hr,h⟩]
  exact ((mesh_spec S hr).2.2 x h).choose_spec

lemma snap_eq {x y : E} (hx : x ∈ S) (hy : y ∈ S) (hr : 0 ≤ r)
    (h : snap S r x = snap S r y) : dist x y ≤ 2*r := by
  have h₁ := (snap_spec hx hr).2
  have h₂ := (snap_spec hy hr).2
  rw [← h,dist_comm] at h₂
  rw [two_mul]
  exact (dist_triangle _ _ _).trans (add_le_add h₁ h₂)

lemma mesh_labels {Ω V : Type*} {I : Finset Ω} {f : Ω → E} {g : Ω → V}
    (hr : 0 ≤ r) (h : ∀ x ∈ I, ∀ y ∈ I, dist (f x) (f y) ≤ 2*r → g x = g y) :
    #(I.image g) ≤ #(mesh (I.image f) r) := by
  apply (images_le_of_refine (f := fun i => snap (I.image f) r (f i)) (g := g) ?_).trans
  · apply card_le_card
    intro z hz
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hz
    exact (snap_spec (mem_image_of_mem f hi) hr).1
  exact fun i hi j hj he => h i hi j hj
    (snap_eq (mem_image_of_mem f hi) (mem_image_of_mem f hj) hr he)

end AffineEmbeddings
