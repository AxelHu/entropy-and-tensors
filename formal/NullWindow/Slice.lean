import NullWindow.Axis

noncomputable section
namespace NullWindow
open Finset Function Module ExteriorSieve FactorialThreshold
open scoped Classical

variable {K V W : Type} [Field K] [AddCommGroup V] [Module K V]
  [AddCommGroup W] [Module K W] {k h r a d n : ℕ}


variable {s t : Finset (Submodule K V)} {A H T : Submodule K V}

def residue (R X : Submodule K V) := finrank K X - finrank K ↥(X ⊓ R)

variable [FiniteDimensional K V]

lemma residue_eq (R X : Submodule K V) :
    residue R X + finrank K R = finrank K ↥(X ⊔ R) := by
  have h := X.finrank_sup_add_finrank_inf_eq R
  have h' := Submodule.finrank_mono (inf_le_left : X ⊓ R ≤ X)
  unfold residue
  omega

lemma res_le {X Y : Submodule K V} (R : Submodule K V) (hs : X ≤ Y) :
    residue R X ≤ residue R Y := by
  have h1 := residue_eq R X
  have h2 := residue_eq R Y
  have h3 := Submodule.finrank_mono (sup_le_sup_right hs R)
  omega

lemma res_slice (R X : Submodule K V) (F : V →ₗ[K] W)
    {U : Submodule K W} (hu : R.map F ≤ U) :
    residue R (X ⊓ F.ker) + residue U (X.map F) ≤ residue R X := by
  have h1 := image_cost F X
  have h2 := image_cost F (X ⊓ R)
  have h3 := Submodule.finrank_mono (show (X ⊓ R).map F ≤ X.map F ⊓ U from
    le_inf (Submodule.map_mono inf_le_left) ((Submodule.map_mono inf_le_right).trans hu))
  have h4 := Submodule.finrank_mono (inf_le_left : (X ⊓ F.ker) ⊓ R ≤ X ⊓ F.ker)
  have h5 := Submodule.finrank_mono (inf_le_left : X.map F ⊓ U ≤ X.map F)
  rw [inf_right_comm] at h2
  unfold residue
  omega

/-- Slice one independent vector at a time. This version applies to
both the near and far regions, with different auxiliary spaces. -/
theorem slicing (A T : Submodule K V)
    (R : Submodule K (Alt K V (k+2))) (U : Submodule K (Alt K V (k+1)))
    (hU : ∀ x ∈ T, R.map (probe (k+1) x) ≤ U)
    (he : cod (A ⊔ T) + d ≤ cod A)
    (hB : ∀ B, A ≤ B → B ≤ A ⊔ T → cod A ≤ cod B + d →
      a ≤ residue U (strip B (k+1))) :
    d*a ≤ residue R (strip A (k+2)) := by
  induction d generalizing A with
  | zero => simp
  | succ d ih =>
    have ht : ¬T ≤ A := by
      intro hu
      rw [sup_eq_left.mpr hu] at he
      omega
    have ht' : ∃ x ∈ T, x ∉ A := by
      by_contra! h'
      exact ht fun x hx => h' x hx
    obtain ⟨x,hx,hxA⟩ := ht'
    have hac : A ≤ axis A x := le_sup_left
    have htx : axis A x ≤ A ⊔ T :=
      sup_le_sup_left ((Submodule.span_singleton_le_iff_mem ..).mpr hx) _
    have hsat : axis A x ⊔ T = A ⊔ T :=
      le_antisymm (sup_le htx le_sup_right) (sup_le_sup_right hac _)
    have hax := axis_dim hxA
    have hst := res_slice R (strip A (k+2)) _ (hU _ hx)
    rw [probe_exact hxA k,probe_kernel] at hst
    have h1 := hB _ hac htx (by omega)
    have h2 := ih (axis A x) (by rw [hsat];omega)
      (fun B hb hb' hc => hB B (hac.trans hb) (hb'.trans hsat.le) (by omega))
    rw [Nat.succ_mul]
    exact (Nat.add_le_add h2 h1).trans hst


end NullWindow
end
