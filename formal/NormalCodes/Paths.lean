import NormalCodes.Center

/-! # Central path coordinates

The path is given by its initial word and a list of successive right
increments. At a central quotient, its lifts have one freely varying
initial central symbol. The terminal symbol is a translate of this symbol.
-/

namespace NormalCodes
open Subgroup

abbrev Base (Q : Type*) [Group Q] := Q ⧸ center Q
abbrev down {Q : Type*} [Group Q] := QuotientGroup.mk' (center Q)

structure Chart (Q : Type*) [Group Q] where
  rep : Base Q → Q
  section_rep : ∀ u, down (rep u) = u

variable {Q : Type*} [Group Q]

namespace Chart

noncomputable def choose (Q : Type*) [Group Q] : Chart Q :=
  ⟨Function.surjInv (QuotientGroup.mk'_surjective _),
    Function.rightInverse_surjInv (QuotientGroup.mk'_surjective _)⟩

variable (s : Chart Q)

def label (x : Q) : center Q :=
  ⟨x * (s.rep (down x))⁻¹, by
    apply (QuotientGroup.eq_one_iff _).mp
    change down _ = _
    rw [map_mul, map_inv, s.section_rep, mul_inv_cancel]⟩

lemma reconstruct (x : Q) : (s.label x : Q) * s.rep (down x) = x :=
  inv_mul_cancel_right _ _

lemma reduce (z : center Q) (u : Base Q) : down (z * s.rep u) = u := by
  rw [map_mul, s.section_rep, show down (z : Q) = 1 from
    (QuotientGroup.eq_one_iff _).mpr z.property, one_mul]

/-- For each quotient state there are exactly the lifts indexed by the center. -/
def chart : Q ≃ center Q × Base Q where
  toFun x := (s.label x, down x)
  invFun x := x.1 * s.rep x.2
  left_inv x := s.reconstruct x
  right_inv := by
    rintro ⟨z,u⟩
    apply Prod.ext
    · apply Subtype.ext
      change (z : Q) * s.rep u * (s.rep (down _))⁻¹ = (z : Q)
      rw [s.reduce, mul_inv_cancel_right]
    · exact s.reduce z u

def move (u : Base Q) (a : Q) : center Q :=
  ⟨s.rep u * a * (s.rep (u * down a))⁻¹, by
    apply (QuotientGroup.eq_one_iff _).mp
    change down _ = _
    rw [map_mul, map_mul, map_inv, s.section_rep, s.section_rep, mul_inv_cancel]⟩

/-- Central translation obtained by walking along a sequence of local steps. -/
def walk (u : Base Q) : List Q → center Q
  | [] => 1
  | a :: d => s.move u a * walk (u * down a) d

theorem telescope (u : Base Q) (d : List Q) : s.walk u d = s.move u d.prod := by
  induction d generalizing u with
  | nil =>
    apply Subtype.ext
    simp [walk,move]
  | cons a d ih =>
    rw [walk, ih, List.prod_cons]
    apply Subtype.ext
    simp [move, mul_assoc]

/-- The central coordinate undergoes a right translation depending only
on the quotient state and successive increments. -/
theorem endpoint (x : Q) (d : List Q) :
    s.label (x * d.prod) = s.label x * s.walk (down x) d := by
  rw [s.telescope]
  apply Subtype.ext
  simp [label, move, mul_assoc]

end Chart
namespace Subdirect

variable {J : Type*} {B : J → Type*} [∀ j, Group (B j)]
variable {f : ∀ j, Q →* B j} (hf : Subdirect f)
variable (s : Chart Q) (t : ∀ j, Chart (B j))

def discrepancy (f : ∀ j, Q →* B j) (s : Chart Q) (t : ∀ j, Chart (B j))
    (u : Base Q) : ∀ j, center (B j) :=
  fun j => (t j).label (f j (s.rep u))

/-- A global translation, projected to all sites, is a product of the
initial discrepancy, sitewise walks and inverse final discrepancy. The
projected walks need no global section: their arguments are local. -/
theorem localize (u : Base Q) (d : List Q) :
    hf.onCenter (s.walk u d) * discrepancy f s t (u * down d.prod) =
      discrepancy f s t u * fun j => (t j).walk (hf.next j u) (d.map (f j)) := by
  funext j
  have h (w : Base Q) : down (f j (s.rep w)) = hf.next j w := by
    calc
      _ = hf.next j (down (s.rep w)) := rfl
      _ = _ := by rw [s.section_rep]
  apply Subtype.ext
  change f j (s.walk u d) * ((t j).label (f j (s.rep _)) : B j) =
    ((t j).label (f j (s.rep u)) : B j) * ((t j).walk _ _ : B j)
  rw [s.telescope, (t j).telescope, ← map_list_prod]
  have hd : hf.next j (down d.prod) = down (f j d.prod) := rfl
  simp only [Chart.move, Chart.label, map_mul, map_inv, h,
    hd, mul_assoc, inv_mul_cancel_left]

end Subdirect

end NormalCodes
