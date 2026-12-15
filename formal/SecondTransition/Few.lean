import SecondTransition.Cap
import ExteriorSieve.Merger

noncomputable section
namespace SecondTransition
open Finset Function Module ExteriorSieve FactorialThreshold NullWindow
open scoped Classical

variable {K V W Z : Type} [Field K] [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]
  [AddCommGroup Z] [Module K Z] {ι : Type} {a b c d E n g h t : ℕ}
variable {F P T : Submodule K V} {R L M : Submodule K W} {A : Submodule K Z}

namespace Columns
variable (C : Columns K V W Z ι)
variable {τ : Type} {s : Finset τ} {X : τ → Submodule K V} {Y : τ → Submodule K W}

lemma supply_many (ha : ∀ i ∈ s, C.supplies A (X i) (Y i)) :
    C.supplies A (s.sup X) (s.sup Y) := by
  induction s using Finset.induction_on with
  | empty => rw [sup_empty,sup_empty]; exact C.empty A
  | @insert i s hi ih =>
    rw [sup_insert,sup_insert]
    exact C.combine (ha _ (mem_insert_self ..)) (ih (fun _ h => ha _ (mem_insert_of_mem h)))

variable [FiniteDimensional K V] [FiniteDimensional K W] [FiniteDimensional K Z]

theorem shared_cover (ha : ∀ i ∈ s, C.supplies A (X i) (Y i))
    (hd : ∀ i, a ≤ residue (R.map (C.eval i)) A)
    (hE : residue R M ≤ E) (hc : ∀ i ∈ s, residue M (Y i) ≤ d) :
    ∃ T, C.kernel ≤ T ∧ residue C.kernel T*a ≤ 2*E ∧ ∀ i ∈ s, residue T (X i)*a ≤ 2*d := by
  apply compress
  intro t ht
  have h₀ := C.supply_many (s := t) (X := X) (Y := Y) (fun i hi => ha i (ht hi))
  have h₁ := C.mixed_cost h₀ hd le_rfl
  have h₂ := group_budget (s := t) (X := Y) (fun i hi => hc i (ht hi))
  exact h₁.trans ((buffer R M _).trans (Nat.add_le_add hE h₂))

theorem exterior_cover {C : Columns K V W (Alt K Z (h+1)) ι}
    {B : Submodule K Z} {F : ι → Submodule K Z}
    (ha : ∀ i ∈ s, C.supplies (strip B (h+1)) (X i) (Y i))
    (hr : ∀ i, R.map (C.eval i) ≤ strip (F i) (h+1))
    (hd : ∀ i, (cod (B ⊔ F i)).choose (h+1)+a ≤ (cod B).choose (h+1))
    (hE : residue R M ≤ E) (hc : ∀ i ∈ s, residue M (Y i) ≤ d) :
    ∃ T, C.kernel ≤ T ∧ residue C.kernel T*a ≤ 2*E ∧ ∀ i ∈ s, residue T (X i)*a ≤ 2*d := by
  refine C.shared_cover ha (fun i => le_trans ?_ (suppressed (hr i) _)) hE hc
  unfold residue
  rw [meet_strips,rank_strip,rank_strip]
  have := hd i
  omega

end Columns


end SecondTransition
end
