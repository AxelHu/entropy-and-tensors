import ExtremeBalls.Configuration

/-! Strict improvement for the actual squared radius after optimal deletion. There is a common intermediate closed radius. -/
noncomputable section
namespace ExtremeBalls
open Finset
open scoped Classical RealInnerProductSpace

variable {W E : Type} [Fintype W] [Dist E] {p : W → E} {r : ℝ} {k : ℕ}

def feasible (p : W → E) (k : ℕ) (S : Finset W) : Set ℝ :=
  {u | 0 ≤ u ∧ ∃ D : Finset W, #D ≤ k ∧ ∃ x : E, ∀ z ∈ S, z ∉ D → dist (p z) x ^ 2 ≤ u}

def radiusSq (p : W → E) (k : ℕ) (S : Finset W) := sInf (feasible p k S)

def AllExtreme (p : W → E) (k : ℕ) :=
  ∀ z : W, radiusSq p k (univ.erase z) < radiusSq p k univ

lemma common {α : Type} [Fintype α] {f : α → ℝ} (hr : 0 < r)
    (h : ∀ x, f x < r) : ∃ u : ℝ, 0 < u ∧ u < r ∧ ∀ x, f x ≤ u := by
  let J := insert (0:ℝ) (univ.image f)
  obtain ⟨a,ha,hm⟩ := exists_max_image J id (insert_nonempty _ _)
  have hp : 0 ≤ a := hm _ (mem_insert_self _ _)
  have hl : a < r := by
    rcases mem_insert.mp ha with rfl|h'
    · exact hr
    obtain ⟨x,_,rfl⟩ := mem_image.mp h'
    exact h x
  obtain ⟨u,hu,h'⟩ := exists_between hl
  exact ⟨u,hp.trans_lt hu,h',fun x =>
    le_trans (hm _ (mem_insert_of_mem (mem_image_of_mem f (mem_univ x)))) hu.le⟩

lemma Exact.bound (h : Exact p r k) (hr : 0 < r) :
    ∃ u, 0 < u ∧ u < r ∧ ∀ z, u ∈ feasible p k (univ.erase z) := by
  choose D hd x hx using h.2
  let f (i : W × W) := if i.2 ≠ i.1 ∧ i.2 ∉ D i.1 then dist (p i.2) (x i.1)^2 else 0
  have hf : ∀ i, f i < r := by
    intro i
    unfold f
    split
    · rename_i ht
      exact hx i.1 i.2 ht.1 ht.2
    exact hr
  obtain ⟨u,hu,he,hh⟩ := common hr hf
  refine ⟨u,hu,he,fun z => ⟨hu.le,D z,hd z,x z,?_⟩⟩
  intro y hy h'
  have e := hh (z,y)
  simpa [f,(mem_erase.mp hy).1,h'] using e

lemma Exact.lower (h : Exact p r k) {u : ℝ} (hu : u ∈ feasible p k univ) : r ≤ u := by
  by_contra! ht
  obtain ⟨_,D,hd,x,hx⟩ := hu
  exact h.1 ⟨D,hd,x,fun i _ he => (hx i (mem_univ _) he).trans_lt ht⟩

lemma Exact.radius (h : Exact p r k) (hr : 0 < r) (ha : Attains p r k) :
    radiusSq p k univ = r := by
  obtain ⟨D,hd,x,hx⟩ := ha
  have hg : r ∈ feasible p k univ := ⟨hr.le,D,hd.le,x,fun i _ hi => hx i hi⟩
  exact le_antisymm (csInf_le ⟨0,fun _ hu => hu.1⟩ hg)
    (le_csInf ⟨_,hg⟩ (fun _ hu => h.lower hu))

lemma Exact.all (h : Exact p r k) (hr : 0 < r) (ha : Attains p r k) : AllExtreme p k := by
  obtain ⟨_,_,ht,he⟩ := h.bound hr
  intro z
  rw [h.radius hr ha]
  exact lt_of_le_of_lt (csInf_le ⟨0,fun _ hu => hu.1⟩ (he z)) ht

#print axioms Exact.all

end ExtremeBalls
