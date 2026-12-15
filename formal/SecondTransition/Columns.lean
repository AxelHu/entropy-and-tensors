import NullWindow.Spaces
import NullWindow.Slice

noncomputable section
namespace SecondTransition
open Finset Function Module ExteriorSieve FactorialThreshold NullWindow
open scoped Classical

variable {K V W Z : Type} [Field K] [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]
  [AddCommGroup Z] [Module K Z] {ι : Type} {a b c d E n g h t : ℕ}
variable {F P T : Submodule K V} {R L M : Submodule K W} {A : Submodule K Z}

/-- A collection of coordinate functionals on projected directions
and the corresponding evaluations on the mixed span. -/
structure Columns (K V W Z : Type) [Field K] [AddCommGroup V] [Module K V]
    [AddCommGroup W] [Module K W] [AddCommGroup Z] [Module K Z] (ι : Type) where
  coord : ι → V →ₗ[K] K
  eval : ι → W →ₗ[K] Z

namespace Columns

variable (C : Columns K V W Z ι)

def kernel : Submodule K V := ⨅ i, (C.coord i).ker

def supplies (A : Submodule K Z) (P : Submodule K V) (L : Submodule K W) :=
  ∀ v ∈ P, ∀ x ∈ A, ∃ m ∈ L, ∀ i, C.eval i m = C.coord i v • x

lemma empty (A : Submodule K Z) : C.supplies A ⊥ ⊥ := by
  intro v hv x _
  rw [Submodule.mem_bot] at hv
  subst v
  exact ⟨0,zero_mem _,fun _ => by simp⟩

lemma combine (ha : C.supplies A P L) (hb : C.supplies A T M) :
    C.supplies A (P ⊔ T) (L ⊔ M) := by
  intro v hv x hx
  obtain ⟨u,hu,t,ht,rfl⟩ := Submodule.mem_sup.mp hv
  obtain ⟨a,haa,hea⟩ := ha u hu x hx
  obtain ⟨b,hbb,heb⟩ := hb t ht x hx
  exact ⟨a+b,Submodule.mem_sup.mpr ⟨a,haa,b,hbb,rfl⟩,fun i => by
    rw [map_add,hea,heb,map_add,add_smul]⟩

lemma cut (ha : C.supplies A P L) (i : ι) :
    C.supplies A (P ⊓ (C.coord i).ker) (L ⊓ (C.eval i).ker) := by
  intro v hv x hx
  obtain ⟨m,hm,he⟩ := ha v hv.1 x hx
  exact ⟨m,⟨hm,LinearMap.mem_ker.mpr (by
    rw [he,LinearMap.mem_ker.mp hv.2,zero_smul])⟩,he⟩

lemma full (ha : C.supplies A P L) {i : ι} (hg : ¬ P ≤ (C.coord i).ker) :
    A ≤ L.map (C.eval i) := by
  obtain ⟨v,hv,hg⟩ := Set.not_subset.mp hg
  have h0 : C.coord i v ≠ 0 := fun h => hg (LinearMap.mem_ker.mpr h)
  intro x hx
  obtain ⟨m,hm,he⟩ := ha v hv _ (A.smul_mem ((C.coord i v)⁻¹) hx)
  exact ⟨m,hm,by rw [he,smul_inv_smul₀ h0]⟩

variable [FiniteDimensional K V]

lemma step (P : Submodule K V) (i : ι) :
    residue C.kernel P ≤ residue C.kernel (P ⊓ (C.coord i).ker)+1 := by
  have h₁ := image_cost (C.coord i) P
  have h₂ := (P.map (C.coord i)).finrank_le
  rw [finrank_self] at h₂
  have h₃ : C.kernel ≤ (C.coord i).ker := iInf_le _ i
  unfold residue
  rw [inf_assoc,inf_eq_right.mpr h₃]
  omega

variable [FiniteDimensional K W] [FiniteDimensional K Z]

/-- For each independent bad coordinate, pay the full coefficient defect.
The coordinate functionals need not be independent on the whole space. -/
theorem mixed_cost (ha : C.supplies A P L)
    (hd : ∀ i, a ≤ residue (R.map (C.eval i)) A)
    (hg : g ≤ residue C.kernel P) : g*a ≤ residue R L := by
  induction g generalizing P L with
  | zero => simp
  | succ g ih =>
    have h₁ : ¬P ≤ C.kernel := by
      intro hf
      unfold residue at hg
      rw [inf_eq_left.mpr hf] at hg
      omega
    have h₂ : ∃ i, ¬P ≤ (C.coord i).ker := by
      by_contra! ht
      exact h₁ (le_iInf ht)
    obtain ⟨i,hi⟩ := h₂
    have hu := ih (C.cut ha i) (by have := C.step P i; omega)
    have hv := (hd i).trans (res_le _ (C.full ha hi))
    have ht := res_slice R L (C.eval i) le_rfl
    rw [Nat.succ_mul]
    exact (Nat.add_le_add hu hv).trans ht

end Columns


end SecondTransition
end
