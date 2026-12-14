import GroupCompression.Slope
import Mathlib.Order.Sublattice

/-! The normal subgroup lattice, with commutator as its tensor operation. -/
noncomputable section
namespace GroupCompression
open Subgroup
open scoped commutatorElement
variable {G : Type*} [Group G]

def normals (G : Type*) [Group G] : Sublattice (Subgroup G) where
  carrier := {K | K.Normal}
  infClosed' := by
    intro A ha B hb
    haveI : A.Normal := ha
    haveI : B.Normal := hb
    change (A ⊓ B : Subgroup G).Normal
    infer_instance
  supClosed' := by
    intro A ha B hb
    haveI : A.Normal := ha
    haveI : B.Normal := hb
    change (A ⊔ B : Subgroup G).Normal
    infer_instance

abbrev NG (G : Type*) [Group G] := ↥(normals G)

instance norm_inst (A : NG G) : A.val.Normal := A.property

def nbot (G : Type*) [Group G] : NG G := ⟨⊥,show (⊥ : Subgroup G).Normal from inferInstance⟩
def ntop (G : Type*) [Group G] : NG G := ⟨⊤,show (⊤ : Subgroup G).Normal from inferInstance⟩

def bracket (A B : NG G) : NG G :=
  ⟨⁅A.val,B.val⁆,show (⁅A.val,B.val⁆ : Subgroup G).Normal from inferInstance⟩

lemma bracket_sup (A B C : Subgroup G) [A.Normal] [B.Normal] [C.Normal] :
    ⁅A ⊔ B,C⁆ = ⁅A,C⁆ ⊔ ⁅B,C⁆ := by
  refine le_antisymm (commutator_le.mpr ?_) (sup_le
    (commutator_mono le_sup_left le_rfl) (commutator_mono le_sup_right le_rfl))
  intro w hw z hz
  obtain ⟨x,hx,y,hy,rfl⟩ := mem_sup_of_normal_right.mp hw
  rw [show ⁅x*y,z⁆ = x * ⁅y,z⁆ * x⁻¹ * ⁅x,z⁆ by simp only [commutatorElement_def]; group]
  apply mul_mem
  · exact (le_sup_right : ⁅B,C⁆ ≤ (⁅A,C⁆ ⊔ ⁅B,C⁆ : Subgroup G)) (Normal.conj_mem (inferInstance : (⁅B,C⁆ : Subgroup G).Normal)
      _ (commutator_mem_commutator hy hz) x)
  · exact (le_sup_left : ⁅A,C⁆ ≤ (⁅A,C⁆ ⊔ ⁅B,C⁆ : Subgroup G)) (commutator_mem_commutator hx hz)

lemma pairing (G : Type*) [Group G] : Pairing (bracket (G := G)) where
  left A B C := Subtype.ext (bracket_sup A.val B.val C.val)
  right A B C := by
    apply Subtype.ext
    change ⁅A.val,B.val ⊔ C.val⁆ = ⁅A.val,B.val⁆ ⊔ ⁅A.val,C.val⁆
    rw [commutator_comm,bracket_sup,commutator_comm _ A.val,commutator_comm C.val A.val]

lemma bracket_left (X : NG G) : bracket (nbot G) X = nbot G :=
  Subtype.ext (commutator_bot_left X.val)

lemma bracket_right (X : NG G) : bracket X (nbot G) = nbot G :=
  Subtype.ext (commutator_bot_right X.val)

variable [Finite G]

lemma len_strict {A B : Subgroup G} (h : A < B) : len A < len B := by
  have hc : Nat.card A < Nat.card B := lt_of_not_ge fun hd =>
    h.ne (Subgroup.eq_of_le_of_card_ge h.le hd)
  exact Real.log_lt_log (pos _) (by exact_mod_cast hc)

lemma len_modular (A B : Subgroup G) [B.Normal] :
    len (A ⊔ B : Subgroup G) + len (A ⊓ B : Subgroup G) = len A + len B := by
  have h := len_rel (show B ≤ A ⊔ B from le_sup_right)
  rw [relIndex_sup_right,← inf_relIndex_left,len_rel inf_le_left] at h
  linarith

def logScale (G : Type*) [Group G] [Finite G] : Scale (NG G) where
  w A := len A.val
  strict := fun _ _ h => len_strict h
  modular A B := len_modular A.val B.val

end GroupCompression
