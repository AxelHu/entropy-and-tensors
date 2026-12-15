import AffineEmbeddings.Capacity

/-! Cover approximate output sums by a genuine translation packet. -/

noncomputable section
namespace AffineEmbeddings
open Finset
open scoped Classical

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
variable {A : Type*}

namespace Model
variable (m : Model E F A)

open AdditiveGrowth

variable {m} [Fintype A]

def Approximates (base : m.State) (n : ℕ) (S : Finset F) : Prop :=
  ∀ x ∈ S, ∃ t : m.State, t.size = base.size ∧ Osc m.X t.emb base.emb (m.unit n/8) ∧
    dist x t.anchor ≤ m.unit n/32

lemma mesh_price (P : Finset m.State) (n : ℕ) (hP : P.Nonempty)
    (he : ∀ s ∈ P, ∀ t ∈ P, s.size = t.size)
    (ho : ∀ s ∈ P, ∀ t ∈ P, Osc m.X s.emb t.emb (m.unit n/4)) :
    Real.log #(mesh (P.image State.anchor) (m.unit n)) ≤ m.capacity n := by
  let Z := P.image State.anchor
  let U := mesh Z (m.unit n)
  have Upos : U.Nonempty := mesh_ne (hP.image _) (m.unit_pos n).le
  obtain ⟨hsub,hsep,_⟩ := mesh_spec Z (m.unit_pos n).le
  have hs : ∀ x ∈ U, ∃ t ∈ P, t.anchor = x := fun x hx => mem_image.mp (hsub hx)
  obtain ⟨t,_⟩ := hP
  letI : Nonempty m.State := ⟨t⟩
  choose! f hf hg using hs
  have h' : U.image f ⊆ P := by
    intro x hx
    obtain ⟨u,hu,rfl⟩ := mem_image.mp hx
    exact hf _ hu
  have hp : m.Pool n (U.image f) := by
    refine ⟨fun a ha b hb => he a (h' ha) b (h' hb),
      fun a ha b hb => ho a (h' ha) b (h' hb),?_⟩
    intro a ha b hb hn
    obtain ⟨x,hx,rfl⟩ := mem_image.mp ha
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hb
    rw [hg x hx,hg y hy]
    exact hsep _ hx _ hy (fun h => hn (congrArg f h))
  have hinj : Set.InjOn f U := by
    intro x hx y hy h
    rw [← hg x hx,← hg y hy,h]
  have h := hp.le_cap (Upos.image _)
  rw [card_image_of_injOn hinj] at h
  exact h

lemma Approximates.cover {base : m.State} {n : ℕ} {S : Finset F}
    (h : Approximates base n S) (hs : S.Nonempty) :
    closeTo S m.Y ((1/4)*(2*m.unit n)/16) ∧
    ∃ U : Finset F, closeTo S U (2*m.unit n) ∧ Real.log #U ≤ m.capacity n := by
  letI : Nonempty m.State := ⟨base⟩
  choose! f he ho hd using h
  let P := S.image f
  have hn : P.Nonempty := hs.image f
  have hf (s) (h : s ∈ P) :
      s.size = base.size ∧ Osc m.X s.emb base.emb (m.unit n/8) := by
    obtain ⟨x,hx,rfl⟩ := mem_image.mp h
    exact ⟨he x hx,ho x hx⟩
  refine ⟨?_,mesh (P.image State.anchor) (m.unit n),?_,mesh_price P n hn ?_ ?_⟩
  · intro x hx
    exact ⟨_,(f x).anchor_mem,(hd x hx).trans_eq (by ring)⟩
  · intro x hx
    have hm := mem_image_of_mem State.anchor (show f x ∈ P from mem_image_of_mem f hx)
    obtain ⟨z,hz,dz⟩ := (mesh_spec _ (m.unit_pos n).le).2.2 _ hm
    exact ⟨z,hz,(dist_triangle x (f x).anchor z).trans (by linarith only [hd x hx,dz,m.unit_pos n])⟩
  · exact fun _ hx _ hy => (hf _ hx).1.trans (hf _ hy).1.symm
  exact fun _ hx _ hy => ((hf _ hx).2.add (hf _ hy).2.symm).mono (by linarith)

end Model

end AffineEmbeddings
