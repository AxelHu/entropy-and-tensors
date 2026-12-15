import ToleranceTrees.Force
import ToleranceTrees.Scan

/-! A failure inherited from the predecessor bag only needs new witnesses for fresh labels. -/
noncomputable section
namespace ToleranceTrees
open Finset
open scoped Classical

variable {V : Type*} [DecidableEq V]

def cover (P : Family V) := P.biUnion id

def fresh (U D : Finset V) (R : Family V) := (U ∩ D) \ cover R

variable {R P : Family V} {U U' D L y p : Finset V} {t d : ℕ}

@[simp] lemma mem_cover {v : V} : v ∈ cover P ↔ ∃ z ∈ P, v ∈ z := by simp [cover]

lemma inherit_bound (hp : p ∈ R) (hy : Link y p R) (hlu : L ⊆ U)
    (hd : y ⊆ D) (h : reject t R L) :
    t + 1 - #(L \ y) ≤ #(fresh U D R ∩ y) := by
  have hu : L \ p ⊆ L \ y ∪ (fresh U D R ∩ y) := by
    intro v hv
    obtain ⟨hl,hn⟩ := mem_sdiff.mp hv
    by_cases hv' : v ∈ y
    · have hn' : v ∉ cover R := by
        intro h'
        obtain ⟨z,hz,hm⟩ := mem_cover.mp h'
        exact hn (hy z hz (mem_inter.mpr ⟨hv',hm⟩))
      exact mem_union_right _ (mem_inter.mpr
        ⟨mem_sdiff.mpr ⟨mem_inter.mpr ⟨hlu hl,hd hv'⟩,hn'⟩,hv'⟩)
    exact mem_union_left _ (mem_sdiff.mpr ⟨hl,hv'⟩)
  have ha := (card_le_card hu).trans (card_union_le _ _)
  have hb := h p hp
  omega

lemma spend (hs : U' ⊆ U) (D y : Finset V) (R : Family V) :
    #(fresh U' D (insert y R)) + #(fresh U D R ∩ y) ≤ #(fresh U D R) := by
  have hx : fresh U' D (insert y R) ⊆ fresh U D R \ y := by
    intro v hv
    obtain ⟨h,hn⟩ := mem_sdiff.mp hv
    refine mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨?_,?_⟩,?_⟩
    · exact mem_inter.mpr ⟨hs (mem_inter.mp h).1,(mem_inter.mp h).2⟩
    · intro h'
      obtain ⟨z,hz,he⟩ := mem_cover.mp h'
      exact hn (mem_cover.mpr ⟨z,mem_insert_of_mem hz,he⟩)
    exact fun hy => hn (mem_cover.mpr ⟨_,mem_insert_self _ _,hy⟩)
  exact (Nat.add_le_add_right (card_le_card hx) _).trans_eq (card_sdiff_add_card_inter _ _)

lemma Scan.remove (sc : Scan R P) (hd : ∀ z ∈ P, z ⊆ D)
    (hlu : L ⊆ U) (hr : reject t R L) (hc : #L + #(fresh U D R) ≤ d) :
    Piece d (region t P L U) := by
  induction sc generalizing L U with
  | done => exact finish (by omega)
  | @step R P y p hp hy ht ih =>
    apply force hlu
    intro L' U' hl hl' hu he hb
    apply ih (fun z hz => hd z (mem_insert_of_mem hz)) hl' (reject_insert.mpr ⟨he,hr.mono hl⟩)
    have hm := inherit_bound hp hy hlu (hd y (mem_insert_self _ _)) hr
    have hs := spend hu D y R
    omega

end ToleranceTrees
