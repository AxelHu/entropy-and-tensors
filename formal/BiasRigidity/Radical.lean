import BiasRigidity.Phase

/-! The width counts cosets of the partial radical. We use the
direction needed for a size bound, also for vector-valued maps. -/
namespace BiasRigidity
open Set Filter Topology BiasSpectrum
open scoped BigOperators Classical
noncomputable section

variable {κ : Type} [DecidableEq κ] {A : Type} [AddCommGroup A]
  {X : κ → Type} [∀ i, AddCommGroup (X i)]
  {H : Slot κ → Type} [∀ s, AddCommGroup (H s)]
  {P : (∀ s, H s) → A} {F : ∀ s, (∀ i, X i) → H s}

variable {f : (∀ i, X i) → ℂ}

def atSlot (i : κ) (x : ∀ j, X j) (a : X i) :=
  input i x (Pi.single i a)

lemma atSlot_self (i : κ) (x y : ∀ j, X j) : atSlot i x (y i) = input i x y := by
  funext j;by_cases h : i = j
  · subst j;simp [atSlot,input]
  simp [atSlot,input,h]

def component (hf : IsPhase f) (i : κ) (x : ∀ j, X j) : AddChar (X i) ℂ where
  toFun a := f (atSlot i x a)
  map_zero_eq_one' := by rw [atSlot,Pi.single_zero];exact (hf i x).1
  map_add_eq_mul' a b := by unfold atSlot;rw [Pi.single_add,(hf i x).2]

def radical (hf : IsPhase f) (i : κ) : AddSubgroup (X i) where
  carrier := {a | ∀ x, component hf i x a = 1}
  zero_mem' := fun x => AddChar.map_zero_eq_one _
  add_mem' := fun ha hb x => by rw [AddChar.map_add_eq_mul,ha x,hb x,one_mul]
  neg_mem' := fun ha x => by rw [AddChar.map_neg_eq_inv,ha x,inv_one]

variable [Fintype κ] [∀ i, Fintype (X i)]

lemma index_bound (f : (∀ i, X i) → ℂ) (i : κ) (R : AddSubgroup (X i))
    (he : ∀ x y, slices f i x = slices f i y → x i - y i ∈ R) :
    R.index ≤ width f i := by
  choose a ha using fun z : range (slices f i) => z.property
  rw [AddSubgroup.index_eq_card]
  apply Nat.card_le_card_of_surjective (fun z => QuotientAddGroup.mk' R (a z i))
  intro q
  obtain ⟨v,rfl⟩ := QuotientAddGroup.mk'_surjective R q
  let y : ∀ j, X j := Pi.single i v
  let z : range (slices f i) := ⟨slices f i y,y,rfl⟩
  refine ⟨z,QuotientAddGroup.eq_iff_sub_mem.mpr ?_⟩
  have hx := he (a z) y (ha z)
  simpa only [y,Pi.single_eq_same] using hx

lemma radical_bound (hf : IsPhase f) (i : κ) : (radical hf i).index ≤ width f i := by
  apply index_bound
  intro x y he
  change ∀ z, component hf i z (x i - y i) = 1
  intro z
  let χ := component hf i z
  have h : χ (x i) = χ (y i) := by
    change f (atSlot i z (x i)) = f (atSlot i z (y i))
    rw [atSlot_self,atSlot_self]
    exact congrFun he z
  change χ (x i - y i) = 1
  rw [sub_eq_add_neg,χ.map_add_eq_mul,h,←χ.map_add_eq_mul,add_neg_cancel,χ.map_zero_eq_one]

theorem phase_rigidity (hk : 2 ≤ Fintype.card κ) {a : ℝ} (ha : 0 < a) :
    ∃ B : ℕ, ∀ (Y : κ → Type) [∀ i, AddCommGroup (Y i)] [∀ i, Fintype (Y i)]
      (g : (∀ i, Y i) → ℂ) (hg : IsPhase g), ‖𝔼 x, g x‖ = a →
        ∀ i, (radical hg i).index ≤ B := by
  obtain ⟨B,hB⟩ := phase_width hk ha
  exact ⟨B,fun Y _ _ g hg he i => (radical_bound hg i).trans (hB Y g hg he i)⟩

#print axioms phase_rigidity

end
end BiasRigidity
