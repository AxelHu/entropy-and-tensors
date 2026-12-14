import MixedSubstitution.PrefixCut

/-! Cost of a local refinement: an image lying w powers deep has rank
at most one w-th of the interval length. -/
namespace MixedSubstitution
open LayerPacking
open BiasCompression Submodule
noncomputable section
variable {p : ℕ} {X Y Z W : Type*} [AddCommGroup X] [AddCommGroup Y]
  [AddCommGroup Z] [AddCommGroup W]


open SlidingPencil
variable [Finite X]

lemma soc_image (E C : Submodule ℤ X) :
    soc p E C = cod p (C ⊔ E.map (scale p 1)) - cod p E := by
  have h := rk_ker E C (scale p 1)
  rw [rk] at h
  rw [soc,cod,cod,cod,cod,←sub_div,←sub_div]
  unfold depth scale at *
  congr 1; linarith

lemma soc_mono {A C : Submodule ℤ X} (h : A ≤ C) (E : Submodule ℤ X) :
    soc p E C ≤ soc p E A := by
  rw [soc_image,soc_image]
  exact sub_le_sub (cod_anti (sup_le_sup_right h _)) le_rfl

lemma soc_bound (E C : Submodule ℤ X) :
    soc p E C ≤ dropP p C :=
  sub_le_sub_left (cod_anti inf_le_right) _

def relDrop (p i : ℕ) (E A : Submodule ℤ X) :=
  cod p (E ⊓ depth p i A) - cod p (E ⊓ depth p (i+1) A)

lemma relDrop_step (E A : Submodule ℤ X) (i : ℕ) :
    relDrop p (i+1) E A ≤ relDrop p i E A := by
  apply gap_inject _ _ _ _ 1 (inf_le_inf_left _ (depth_incr _ (Nat.le_succ i)))
  · rintro x ⟨hx,hy⟩
    rw [depth_add A (i+1) 1] at hy
    exact ⟨E.nsmul_mem hx _,hy⟩
  · rintro x ⟨hx,hy⟩
    have e : p^1 • x ∈ E ⊓ depth p i A := hy
    exact ⟨hx.1,by rw [depth_add A i 1];exact e.2⟩

lemma relDrop_mul {E A : Submodule ℤ X} (ha : A ≤ E) (w : ℕ) :
    w * relDrop p w E A ≤ cod p A - cod p (E ⊓ depth p w A) := by
  induction w with
  | zero => simp [inf_eq_right.mpr ha]
  | succ w ih =>
    push_cast
    have h := mul_le_mul_of_nonneg_left (relDrop_step (p:=p) E A w) (Nat.cast_nonneg (α:=ℝ) w)
    have e := relDrop_step (p:=p) E A w
    unfold relDrop at *
    linarith

lemma deep_soc {E A C : Submodule ℤ X} {w : ℕ} (ha : A ≤ E)
    (hc : E ⊓ depth p w A ≤ C) :
    w * soc p E C ≤ cod p A - cod p E := by
  have e : soc p E (E ⊓ depth p w A) = relDrop p w E A := by
    rw [soc,relDrop,depth_add A w 1]
    congr 2
    ext x
    constructor
    · rintro ⟨hx,hy⟩
      exact ⟨hx,hy.2⟩
    · rintro ⟨hx,hy⟩
      exact ⟨hx,E.nsmul_mem hx _,hy⟩
  apply le_trans (mul_le_mul_of_nonneg_left (soc_mono hc E) (Nat.cast_nonneg _))
  rw [e]
  exact (relDrop_mul ha w).trans (sub_le_sub_left (cod_anti inf_le_left) _)

end
end MixedSubstitution
