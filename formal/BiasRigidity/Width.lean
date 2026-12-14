import BiasRigidity.Equality

/-! The essential size of an input is the number of its distinct
slices. At center equality each slice factors through a singleton
alphabet. -/
namespace BiasRigidity
open Set Filter Topology BiasSpectrum
open scoped BigOperators Classical
noncomputable section

variable {κ : Type} [DecidableEq κ] {A : Type} [AddCommGroup A]
  {X : κ → Type} [∀ i, AddCommGroup (X i)]
  {H : Slot κ → Type} [∀ s, AddCommGroup (H s)]
  {P : (∀ s, H s) → A} {F : ∀ s, (∀ i, X i) → H s}

def slices (f : (∀ i, X i) → ℂ) (i : κ) (y : ∀ i, X i) :=
  fun x => f (input i x y)

def width (f : (∀ i, X i) → ℂ) (i : κ) := Nat.card (range (slices f i))

private lemma cardinal {U V W : Type} [Finite W] (f : U → V) (g : U → W)
    (h : ∀ x y, g x = g y → f x = f y) : Nat.card (range f) ≤ Nat.card W := by
  choose r hr using fun x : range f => x.property
  apply Nat.card_le_card_of_injective (fun x => g (r x))
  intro x y he
  exact Subtype.ext ((hr x).symm.trans ((h _ _ he).trans (hr y)))

variable [Fintype κ] [∀ i, Fintype (X i)] [∀ s, Fintype (H s)]

lemma singletons (hp : Form P) (hf : Realizes F) (χ : AddChar A ℂ)
    (he : bias χ (fun x => P (assemble F x)) = bias χ P)
    (a b : ∀ t, H t) (h : ∀ t : Slot κ, t.val.card = 1 → a t = b t) :
    χ (P a) = χ (P b) := by
  have hm : ∀ D : Finset (Slot κ),
      χ (P (a + ∑ s ∈ D, Pi.single s ((b-a) s))) = χ (P a) := by
    intro D
    induction D using Finset.induction_on with
    | empty => simp
    | @insert s D hs ih =>
      rw [Finset.sum_insert hs,add_comm (Pi.single s _),←add_assoc]
      by_cases hh : 2 ≤ s.val.card
      · rw [inactive hp hf χ he s hh,ih]
      have h₀ := Finset.card_pos.mpr s.property
      rw [Pi.sub_apply,h s (by omega),sub_self,Pi.single_zero,add_zero,ih]
  simpa only [Finset.univ_sum_single,add_sub_cancel] using (hm Finset.univ).symm

def oneSlot (i : κ) : Slot κ := ⟨{i},Finset.singleton_nonempty i⟩

lemma width_center (hp : Form P) (hf : Realizes F) (χ : AddChar A ℂ)
    (he : bias χ (fun x => P (assemble F x)) = bias χ P) (i : κ) :
    width (fun x => χ (P (assemble F x))) i ≤ Nat.card (H (oneSlot i)) := by
  apply cardinal _ (F (oneSlot i))
  intro x y h
  funext z
  apply singletons hp hf χ he
  intro t ht
  by_cases hi : i ∈ t.val
  · have e : t = oneSlot i := Subtype.ext (Finset.eq_of_subset_of_card_le
      (show {i} ⊆ t.val from Finset.singleton_subset_iff.mpr hi) (by simp [ht])).symm
    subst t
    have hx : ∀ v, F (oneSlot i) (input i z v) = F (oneSlot i) v := by
      intro v
      apply (hf _).support
      intro j hj
      obtain rfl := Finset.mem_singleton.mp hj
      simp [input]
    exact (hx x).trans (h.trans (hx y).symm)
  exact ((hf t).2 i hi z x).trans ((hf t).2 i hi z y).symm

#print axioms width_center

end
end BiasRigidity
