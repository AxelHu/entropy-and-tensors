import NeumannGap.Geometry

/-! Each edge has one common cell. The uncovered volume is its gap. -/
namespace NeumannGap
open DigitTPP Finset
open Fintype (card)
variable {G I J K : Type*} [Group G] [DecidableEq G] [Fintype G]
  [Fintype I] [Fintype J] [Fintype K] {x : I → G} {y : J → G} {z : K → G}

def p (x : I → G) (z : K → G) (g : G) : ℕ := (bag x z g \ bag x z 1).card
def q (x : I → G) (y : J → G) (z : K → G) (h : G) : ℕ := (bag x y h ∩ bag x z 1).card
def M (x : I → G) (z : K → G) (i : ℕ) : Finset G := {g | p x z g ≤ card I * i}
def N (x : I → G) (y : J → G) (z : K → G) (i : ℕ) : Finset G :=
  {h | q x y z h ≤ card I * i}

@[simp] lemma mem_M {i : ℕ} {g : G} : g ∈ M x z i ↔ p x z g ≤ card I * i := by simp [M]
@[simp] lemma mem_N {i : ℕ} {g : G} : g ∈ N x y z i ↔ q x y z g ≤ card I * i := by simp [N]

variable [Nonempty J]

omit [Fintype G] in
lemma footprint (H : UniqueTriple x y z) {g h : G} {j : J} {k : K}
    (e : z k * g = y j * h) :
    (bag x z g ∪ bag x y h).card + card I = card I * card J + card I * card K := by
  have c := card_union_add_card_inter (bag x z g) (bag x y h)
  letI : Nonempty K := ⟨k⟩
  rw [overlap H g h j k e, size_cell H, size_bag H, size_bag (flip H)] at c
  omega

lemma neumann [Nonempty K] (H : UniqueTriple x y z) :
    card I * card J + card I * card K ≤ card G + card I := by
  obtain ⟨j⟩ := ‹Nonempty J›
  obtain ⟨k⟩ := ‹Nonempty K›
  rw [← footprint H (g := 1) (h := (y j)⁻¹ * z k) (j := j) (k := k) (by group)]
  exact Nat.add_le_add_right (card_le_univ _) _

omit [Fintype G] [Fintype J] in
lemma reverse_diff (H : UniqueTriple x y z) (g : G) :
    (bag x z 1 \ bag x z g).card = p x z g := by
  have e₁ := card_sdiff_add_card_inter (bag x z 1) (bag x z g)
  have e₂ := card_sdiff_add_card_inter (bag x z g) (bag x z 1)
  rw [inter_comm, size_bag H] at e₁
  rw [size_bag H] at e₂
  unfold p
  omega

omit [Fintype G] in
lemma outward (H : UniqueTriple x y z) {g h : G} {j : J} {k : K}
    (e : z k * g = y j * h) :
    q x y z h ≤ p x z g + card I := by
  have hD := reverse_diff H g
  rw [← hD, ← size_cell H g k, ← overlap H g h j k e]
  refine le_trans (card_le_card ?_) (card_union_le _ _)
  intro w hw
  obtain ⟨hy, hd⟩ := mem_inter.mp hw
  by_cases hg : w ∈ bag x z g
  · exact mem_union_right _ (mem_inter.mpr ⟨hg,hy⟩)
  · exact mem_union_left _ (mem_sdiff.mpr ⟨hd,hg⟩)

lemma inward_exact (H : UniqueTriple x y z)
    {g h : G} {j : J} {k : K} (e : z k * g = y j * h) :
    p x z g + (card I * card J + card I * card K) ≤ q x y z h + card G + card I := by
  let D := bag x z 1
  let W := bag x z g ∪ bag x y h
  have hv : p x z g = (D \ bag x z g).card := (reverse_diff H g).symm
  have hW : (univ \ W).card + (card I * card J + card I * card K) = card G + card I := by
    have a := card_sdiff_add_card_eq_card (subset_univ W)
    rw [card_univ] at a
    have b : W.card + card I = _ := footprint H e
    omega
  have sub : D \ bag x z g ⊆ (bag x y h ∩ D) ∪ (univ \ W) := by
    intro w hw
    obtain ⟨hd,hg⟩ := mem_sdiff.mp hw
    by_cases hy : w ∈ bag x y h
    · exact mem_union_left _ (mem_inter.mpr ⟨hy,hd⟩)
    · exact mem_union_right _ (mem_sdiff.mpr ⟨mem_univ _, fun hw => (mem_union.mp hw).elim hg hy⟩)
  have hb : (D \ bag x z g).card ≤ q x y z h + (univ \ W).card :=
    (card_le_card sub).trans (card_union_le _ _)
  omega

lemma inward (H : UniqueTriple x y z)
    (close : card G < card I * card J + card I * card K)
    {g h : G} {j : J} {k : K} (e : z k * g = y j * h) :
    p x z g < q x y z h + card I := by
  have b := inward_exact H e
  omega

omit [Fintype G] in
lemma seed (H : UniqueTriple x y z) (j : J) (k : K) :
    q x y z ((y j)⁻¹ * z k) = card I := by
  rw [q, inter_comm, overlap H 1 _ j k (by group), size_cell H]

lemma first [Nonempty I] (H : UniqueTriple x y z) :
    card J * card K ≤ (N x y z 1).card := by
  let A := bag y z 1
  have ha : A.card = card J * card K := size_bag (flip (rotate H)) 1
  rw [← ha]
  apply card_le_card
  intro h hh
  obtain ⟨j,k,rfl⟩ := in_bag.mp hh
  rw [mem_N, mul_one, seed H, mul_one]

end NeumannGap
