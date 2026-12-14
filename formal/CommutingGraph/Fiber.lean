import CommutingGraph.Tests
import CommutingGraph.Heisenberg

/-! A single unit coordinate fills the entire central commutator fiber, even over composite moduli. -/
noncomputable section
namespace CommutingGraph
open Subgroup Finset
open scoped Classical BigOperators

variable {H : Type*} [Group H]

open scoped commutatorElement
variable [Fintype H]

namespace Heis
variable {n k : ℕ}

def vertical (n k : ℕ) := (project (p:=n) (k:=k)).ker

lemma vertical_iff {x : Heis n k} : x ∈ vertical n k ↔ x.x = 0 ∧ x.y = 0 :=
  Prod.mk.injEq _ _ _ _ |>.to_iff

lemma pair_vertical (x y : Heis n k) : ⁅x,y⁆ ∈ vertical n k := by
  rw [vertical,MonoidHom.mem_ker,map_commutatorElement,
    commutatorElement_eq_one_iff_mul_comm,mul_comm]

lemma stable_vertical (n k : ℕ) : stable ⊤ (vertical n k) :=
  fun x _ y hy => Subgroup.Normal.conj_mem (inferInstance :
    (project (p:=n) (k:=k)).ker.Normal) y hy x

def vertEquiv : vertical n k ≃ ZMod n where
  toFun x := x.val.z
  invFun t := ⟨⟨0,0,t⟩,vertical_iff.mpr ⟨rfl,rfl⟩⟩
  left_inv x := by
    obtain ⟨hx,hy⟩ := vertical_iff.mp x.property
    exact Subtype.ext (Heis.ext hx.symm hy.symm rfl)
  right_inv _ := rfl

variable [NeZero n]

lemma vert_size (n k : ℕ) [NeZero n] : size (vertical n k) = n := by
  rw [size,cells_card,Nat.card_congr vertEquiv,Nat.card_eq_fintype_card,ZMod.card]

lemma row_onto {x : Heis n k} {i : Fin k} (hi : x.x i = 1) :
    cells (vertical n k) ⊆ rowSet ⊤ x := by
  intro z hz
  obtain ⟨hx,hy⟩ := vertical_iff.mp (cells_mem.mp hz)
  let y : Heis n k := ⟨0,Pi.single i z.z,0⟩
  refine Finset.mem_image.mpr ⟨y,cells_mem.mpr (mem_top _),?_⟩
  rw [commutatorElement_def,mul_inv_eq_iff_eq_mul,mul_inv_eq_iff_eq_mul]
  apply Heis.ext
  · change x.x + 0 = z.x + 0 + x.x
    simp [hx]
  · change x.y + y.y = z.y + y.y + x.y
    simp [hy,add_comm]
  change x.z + 0 + x.x ⬝ᵥ Pi.single i z.z = z.z + 0 + z.x ⬝ᵥ Pi.single i z.z +
    x.z + (z.x+0) ⬝ᵥ x.y
  simp [hx,hi,add_comm]

lemma edge_atom (n k : ℕ) [NeZero n] (T : Test) :
    mass ⊤ (vertical n k) ∅ T.E = 1 / ((n:ℝ)^T.e) := by
  have hw (f : T.V → Heis n k) : valid ⊤ (vertical n k) ∅ T.E f :=
    ⟨fun _ => mem_top _,by simp [holds],fun _ _ => pair_vertical _ _⟩
  simp only [mass,weight,hw,if_true,vert_size,Finset.expect_const Finset.univ_nonempty,
    inv_pow,one_div]
  rfl

end Heis

end CommutingGraph
