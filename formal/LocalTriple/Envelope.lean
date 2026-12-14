import LocalTriple.Marker
import Mathlib.Algebra.Group.Action.Sum

/-! # The permutation envelope of two coset spaces -/
namespace LocalTriple.Env
open Subgroup Equiv
noncomputable section
variable {K : Type*} [Group K] (J Y Z : Subgroup K)

abbrev Ω := (K ⧸ Z) ⊕ (K ⧸ Y)
abbrev G := Envelop K (Ω Y Z)
def graph : K →* G Y Z := (MonoidHom.id K).prod (MulAction.toPermHom K (Ω Y Z))
lemma graph_inj : Function.Injective (graph Y Z) := fun _ _ h => congrArg Prod.fst h
def u : Ω Y Z := Sum.inl (QuotientGroup.mk 1)
def v : Ω Y Z := Sum.inr (QuotientGroup.mk 1)
def L : Set (Ω Y Z) := Sum.inl '' foot J Z
def N : Set (Ω Y Z) := Sum.inr '' foot J Y
def S := insert (v Y Z) (L J Y Z)
def R := insert (u Y Z) (N J Y Z)
def P := L J Y Z \ {u Y Z}
def W := insert (v Y Z) (P J Y Z)
def A := keep K (S J Y Z)
def B := keep K (P J Y Z) ⊓ keep K (R J Y Z)
def C := (graph Y Z).range
def D := keep K (W J Y Z)

lemma ul : u Y Z ∈ L J Y Z := ⟨_,origin J Z,rfl⟩
lemma vn : v Y Z ∈ N J Y Z := ⟨_,origin J Y,rfl⟩
lemma vl : v Y Z ∉ L J Y Z := by simp [v,L]
lemma un : u Y Z ∉ N J Y Z := by simp [u,N]
lemma uw : u Y Z ∉ W J Y Z := by simp [W,P,u,v]
lemma vw : v Y Z ∈ W J Y Z := Set.mem_insert _ _

lemma size_S [Finite K] : (S J Y Z).ncard = Z.relIndex J + 1 := by
  unfold S
  rw [Set.ncard_insert_of_notMem (vl _ _ _)]
  unfold L
  rw [Set.ncard_image_of_injective _ Sum.inl_injective,foot_index]

lemma size_R [Finite K] : (R J Y Z).ncard = Y.relIndex J + 1 := by
  unfold R
  rw [Set.ncard_insert_of_notMem (un _ _ _)]
  unfold N
  rw [Set.ncard_image_of_injective _ Sum.inr_injective,foot_index]

lemma ub (g : K) : (graph Y Z g).2 (u Y Z) = u Y Z ↔ g ∈ Z := by
  change Sum.inl (QuotientGroup.mk (g * 1)) = (Sum.inl (QuotientGroup.mk 1) : Ω Y Z) ↔ _
  rw [mul_one,Sum.inl.injEq,eq_comm,QuotientGroup.eq,inv_one,one_mul]

lemma vb (g : K) : (graph Y Z g).2 (v Y Z) = v Y Z ↔ g ∈ Y := by
  change Sum.inr (QuotientGroup.mk (g * 1)) = (Sum.inr (QuotientGroup.mk 1) : Ω Y Z) ↔ _
  rw [mul_one,Sum.inr.injEq,eq_comm,QuotientGroup.eq,inv_one,one_mul]

lemma gl {g : K} (h : g ∈ J) : graph Y Z g ∈ keep K (L J Y Z) := by
  apply kept.mpr
  rintro (x|x)
  · change Sum.inl (g • x) ∈ L J Y Z ↔ Sum.inl x ∈ L J Y Z
    simpa [L] using (foot_mem (D:=Z) (x:=x) h)
  · change Sum.inr (g • x) ∈ L J Y Z ↔ Sum.inr x ∈ L J Y Z
    simp [L]

lemma gn {g : K} (h : g ∈ J) : graph Y Z g ∈ keep K (N J Y Z) := by
  apply kept.mpr
  rintro (x|x)
  · change Sum.inl (g • x) ∈ N J Y Z ↔ Sum.inl x ∈ N J Y Z
    simp [N]
  · change Sum.inr (g • x) ∈ N J Y Z ↔ Sum.inr x ∈ N J Y Z
    simpa [N] using (foot_mem (D:=Y) (x:=x) h)

end
end LocalTriple.Env
