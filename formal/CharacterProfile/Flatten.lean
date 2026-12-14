import CharacterProfile.Boxes
import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.GroupTheory.Commutator.Basic

/-! XY with its flattened abelian law. Ordinary multiplication need not
be a homomorphism; equality of its values is a congruence. -/
noncomputable section
namespace CharacterProfile.Flat
open Finset
open scoped Classical commutatorElement
variable {G X Y : Type*} [Group G] [CommGroup X] [CommGroup Y]
variable (P : X →* G) (R : Y →* G)

def val (t : X × Y) := P t.1 * R t.2

def K : Subgroup (X × Y) where
  carrier := {t | val P R t = 1}
  one_mem' := by simp [val]
  mul_mem' := by
    intro x y hx hy
    change P x.1 * R x.2 = 1 at hx
    change P y.1 * R y.2 = 1 at hy
    change P (x.1*y.1) * R (x.2 * y.2) = 1
    rw [map_mul,mul_comm x.2,map_mul,mul_assoc,← mul_assoc (P y.1),hy,one_mul,hx]
  inv_mem' := by
    intro x hx
    change P x.1 * R x.2 = 1 at hx
    change P (x.1)⁻¹ * R (x.2)⁻¹ = 1
    rw [map_inv,map_inv,eq_inv_of_mul_eq_one_left hx,inv_inv,mul_inv_cancel]

def φ (t : X × Y) := Additive.ofMul (QuotientGroup.mk' (K P R) t)
abbrev A := Additive ((X × Y) ⧸ K P R)

lemma mul (t u : X × Y) : φ P R (t*u) = φ P R t + φ P R u := by
  unfold φ; rw [map_mul]; rfl
lemma inv (t : X × Y) : φ P R t⁻¹ = -φ P R t := by
  unfold φ; rw [map_inv]; rfl
lemma eq (t u : X × Y) : φ P R t = φ P R u ↔ val P R t = val P R u := by
  rw [φ,φ,Additive.ofMul.injective.eq_iff,← inv_mul_eq_one,← map_inv,← map_mul,
    QuotientGroup.mk'_apply,QuotientGroup.eq_one_iff]
  change P (t.1⁻¹ * u.1) * R (t.2⁻¹ * u.2) = 1 ↔ P t.1 * R t.2 = P u.1 * R u.2
  rw [map_mul,map_inv,mul_comm t.2⁻¹,map_mul,map_inv,mul_assoc,← mul_assoc (P u.1),
    ← mul_assoc, mul_inv_eq_one, inv_mul_eq_iff_eq_mul,eq_comm]

lemma zero (t : X × Y) : φ P R t = 0 ↔ val P R t = 1 := by
  have h := eq P R t 1
  rwa [show φ P R 1 = 0 by simp [φ],show val P R 1 = 1 by simp [val]] at h

lemma targets (D : Finset G) : ∃ S : Finset (A P R), S.card ≤ D.card ∧ 0 ∉ S ∧
    ∀ t, val P R t ∈ D → val P R t ≠ 1 → φ P R t ∈ S := by
  let r (c : G) := if h : ∃ t, val P R t = c then h.choose else 1
  refine ⟨(D.image (fun c => φ P R (r c))).erase 0,
    card_erase_le.trans card_image_le,notMem_erase _ _,fun t ht nt => ?_⟩
  refine mem_erase.mpr ⟨mt (zero P R t).mp nt,mem_image.mpr ⟨_,ht,(eq P R _ _).mpr ?_⟩⟩
  have h : ∃ u, val P R u = val P R t := ⟨t,rfl⟩
  unfold r
  rw [dif_pos h]
  exact h.choose_spec

def mistake (x x' : X) (y' : Y) := ⁅P (x*x'⁻¹),R y'⁆

theorem error (a a' x x' : X) (b b' y y' : Y)
    (h : P a * (P a')⁻¹ * (R b * (R b')⁻¹) *
      (R y * P x * (R y' * P x')⁻¹) = 1) :
    ∃ t, φ P R t = (φ P R (a,1) - φ P R (a',1)) +
        (φ P R (1,b) - φ P R (1,b')) + (φ P R (x,y) - φ P R (x',y')) ∧
      val P R t = mistake P R x x' y' := by
  refine ⟨(a,1)*(a',1)⁻¹*((1,b)*(1,b')⁻¹)*((x,y)*(x',y')⁻¹),?_,?_⟩
  · simp only [mul,inv,sub_eq_add_neg]
  simp only [val,Prod.fst_mul,Prod.snd_mul,Prod.fst_inv,Prod.snd_inv,inv_one,mul_one,one_mul]
  rw [mul_comm (a * a'⁻¹),map_mul,map_mul P a,map_inv,map_mul R,map_mul R b,map_inv,
    map_mul R,map_inv, mul_assoc,← mul_assoc _ (R b * _) (R y * _),
    eq_inv_of_mul_eq_one_left h]
  unfold mistake; simp only [map_mul,map_inv,commutatorElement_def];group

end CharacterProfile.Flat
