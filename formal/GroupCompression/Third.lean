import GroupCompression.Size
import Mathlib.GroupTheory.FiniteAbelian.Duality
import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed

/-! Pairing on the third lower-central layer and its character kernels. -/
noncomputable section
namespace GroupCompression
open Subgroup QuotientGroup
open scoped commutatorElement
variable {G : Type*} [Group G]

abbrev Scalar := (AlgebraicClosure ℚ)ˣ
abbrev Q (G : Type*) [Group G] := G ⧸ lowerCentralSeries G 3
abbrev q (G : Type*) [Group G] := mk' (lowerCentralSeries G 3)

lemma third_sep [Group.IsNilpotent G] (h : lowerCentralSeries G 2 ≠ ⊥) :
    ∃ (x : commutator G) (y : G), q G ⁅x.val,y⁆ ≠ 1 := by
  by_contra! hc
  have he : lowerCentralSeries G 2 ≤ lowerCentralSeries G 3 := by
    apply commutator_le.mpr
    intro x hx y _
    exact (QuotientGroup.eq_one_iff _).mp (hc ⟨x,hx⟩ y)
  have hl (n : ℕ) : lowerCentralSeries G 2 ≤ lowerCentralSeries G n := by
    induction n with
    | zero => exact le_top
    | succ n ih => exact he.trans (commutator_mono ih le_rfl)
  obtain ⟨n,hn⟩ := nilpotent_iff_lowerCentralSeries.mp ‹Group.IsNilpotent G›
  exact h (eq_bot_iff.mpr (hn ▸ hl n))

def thirdVal (x : commutator G) (y : G) : center (Q G) := by
  refine ⟨q G ⁅x.val,y⁆,mem_center_iff.mpr ?_⟩
  intro z
  obtain ⟨u,rfl⟩ := mk'_surjective (lowerCentralSeries G 3) z
  symm
  rw [← commutatorElement_eq_one_iff_mul_comm,← map_commutatorElement]
  exact (QuotientGroup.eq_one_iff _).mpr
    (commutator_mem_commutator (commutator_mem_commutator x.property (mem_top y)) (mem_top u))

lemma cProd {L : Type*} [Group L] {a b c : L} (h : ⁅a,c⁆ ∈ center L) :
    ⁅a,b*c⁆ = ⁅a,b⁆ * ⁅a,c⁆ := by
  rw [show ⁅a,b*c⁆ = ⁅a,b⁆ * (b * ⁅a,c⁆ * b⁻¹) by simp only [commutatorElement_def]; group]
  rw [mem_center_iff.mp h b,mul_inv_cancel_right]

lemma cProd' {L : Type*} [Group L] {a b c : L} (h : ⁅b,c⁆ ∈ center L) :
    ⁅a*b,c⁆ = ⁅a,c⁆ * ⁅b,c⁆ := by
  rw [← commutatorElement_inv c (a*b),cProd (show ⁅c,b⁆ ∈ center L from
    commutatorElement_inv b c ▸ (center L).inv_mem h),
    mul_inv_rev,commutatorElement_inv,commutatorElement_inv,← mem_center_iff.mp h _]

def thirdPair (φ : center (Q G) →* Scalar) : commutator G →* G →* Scalar := by
  have he (x : commutator G) (y : G) : ⁅q G x.val,q G y⁆ ∈ center (Q G) := by
    rw [← map_commutatorElement]; exact (thirdVal x y).property
  refine MonoidHom.mk' (fun x => MonoidHom.mk' (fun y => φ (thirdVal x y)) ?_) ?_
  · intro y z
    rw [← map_mul]
    apply congrArg φ
    apply Subtype.ext
    change q G ⁅_,y*z⁆ = q G ⁅_,y⁆ * q G ⁅_,z⁆
    rw [map_commutatorElement,map_mul,map_commutatorElement,map_commutatorElement,cProd (he x z)]
  · intro x y
    apply MonoidHom.ext
    intro z
    change φ (thirdVal (x*y) z) = φ (thirdVal x z) * φ (thirdVal y z)
    rw [← map_mul]
    apply congrArg φ
    apply Subtype.ext
    change q G ⁅x.val*y.val,z⁆ = q G ⁅x.val,z⁆ * q G ⁅y.val,z⁆
    rw [map_commutatorElement,map_mul,map_commutatorElement,map_commutatorElement,cProd' (he y z)]

def hole (φ : center (Q G) →* Scalar) : Subgroup G :=
  (φ.ker.map (center (Q G)).subtype).comap (q G)

instance (φ : center (Q G) →* Scalar) : (hole φ).Normal := by
  have h : (φ.ker.map (center (Q G)).subtype).Normal := by
    constructor
    rintro _ ⟨x,hx,rfl⟩ y
    rw [coe_subtype,mem_center_iff.mp x.property y,mul_inv_cancel_right]
    exact ⟨x,hx,rfl⟩
  exact normal_comap _

lemma mem_hole (φ : center (Q G) →* Scalar) (x : commutator G) (y : G) :
    ⁅x.val,y⁆ ∈ hole φ ↔ thirdPair φ x y = 1 := by
  constructor
  · rintro ⟨u,hu,he⟩
    have hd : u = thirdVal x y := Subtype.ext he
    change φ (thirdVal x y) = 1
    rw [← hd]; exact MonoidHom.mem_ker.mp hu
  · exact fun h => ⟨thirdVal x y,MonoidHom.mem_ker.mpr h,rfl⟩

end GroupCompression
