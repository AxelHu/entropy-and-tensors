import TolerancePairs.Flag
import TolerancePairs.Split

/-! Minimal separators are cliques, including the case of two common neighbours. -/
noncomputable section
namespace TolerancePairs
open Finset ToleranceTrees
open scoped Classical

variable {V : Type*} [DecidableEq V] {J : Family V}
  {B W : Finset V} {x y u v : V}

lemma separated (hxy : x ≠ y) (he : ¬Edge J x y) : Apart J {x,y} x y := by
  refine ⟨fun i => if i = x then 1 else 0,?_,by simp [hxy.symm]⟩
  intro i hi j hj hij
  rcases mem_insert.mp hi with rfl|hi
  · rcases mem_insert.mp hj with rfl|hj
    · rfl
    rw [mem_singleton.mp hj] at hij
    exact (he hij).elim
  rw [mem_singleton.mp hi] at hij ⊢
  rcases mem_insert.mp hj with rfl|hj
  · exact (he (flip hij)).elim
  rw [mem_singleton.mp hj]

lemma joined (hu : Edge J x u) (hv : Edge J y u) :
    ¬ Apart J (insert u {x,y}) x y := by
  rintro ⟨p,hp,h⟩
  exact h ((hp x (by simp) u (by simp) hu).trans (hp y (by simp) u (by simp) hv).symm)

lemma loop (hj : Closed J) (he : Edge J x y) : Edge J x x :=
  hj (show ({x,x} : Finset V) ⊆ {x,y} by simp) he

theorem shared (hj : Closed J) (h : Exact J B)
    (hx : x ∈ B) (hy : y ∈ B) (hxy : x ≠ y) (he : ¬Edge J x y)
    (hu : u ∈ B) (hv : v ∈ B)
    (hu1 : Edge J x u) (hu2 : Edge J y u)
    (hv1 : Edge J x v) (hv2 : Edge J y v) : Edge J u v := by
  by_cases e : u = v
  · subst v
    exact loop hj (flip hu1)
  refine split_extra hj h (insert_subset hx (singleton_subset_iff.mpr hy))
    (separated hxy he) hu hv ?_ e (joined hu1 hu2) (joined hv1 hv2)
  intro e
  rcases mem_insert.mp e with rfl|e
  · exact he (flip hv2)
  rw [mem_singleton.mp e] at hv1
  exact he hv1

theorem separator (hj : Closed J) (h : Exact J B) (hw : W ⊆ B)
    (hx : x ∈ W) (hy : y ∈ W) (hxy : x ≠ y) (he : ¬Edge J x y)
    (hl : ∀ i ∈ W, Edge J i i) :
    ∃ A ⊆ W, x ∈ A ∧ y ∈ A ∧ Apart J A x y ∧ Clique J (W \ A) := by
  let D := W.powerset.filter fun A => x ∈ A ∧ y ∈ A ∧ Apart J A x y
  have hd : D.Nonempty := ⟨{x,y},mem_filter.mpr ⟨mem_powerset.mpr
    (insert_subset hx (singleton_subset_iff.mpr hy)),by simp [separated hxy he]⟩⟩
  obtain ⟨A,ha,hm⟩ := exists_max_image D Finset.card hd
  obtain ⟨ha',hx',hy',he'⟩ := mem_filter.mp ha
  have hs := mem_powerset.mp ha'
  have glue (i) (hi : i ∈ W \ A) : ¬Apart J (insert i A) x y := by
    intro hap
    have e := hm (insert i A) (mem_filter.mpr ⟨mem_powerset.mpr
      (insert_subset (mem_sdiff.mp hi).1 hs),mem_insert_of_mem hx',mem_insert_of_mem hy',hap⟩)
    rw [card_insert_of_notMem (mem_sdiff.mp hi).2] at e
    omega
  refine ⟨A,hs,hx',hy',he',?_⟩
  intro i hi j hj'
  by_cases e : i = j
  · subst j
    exact hl _ (mem_sdiff.mp hi).1
  exact split_extra hj h (hs.trans hw) he' (hw (mem_sdiff.mp hi).1)
    (hw (mem_sdiff.mp hj').1) (mem_sdiff.mp hj').2 e (glue i hi) (glue j hj')

end TolerancePairs
