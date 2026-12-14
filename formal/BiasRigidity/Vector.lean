import BiasRigidity.Dual

/-! The radical of a vector-valued map and the extra slot's contribution. -/
namespace BiasRigidity
open Set Filter Topology BiasSpectrum
open scoped BigOperators Classical
noncomputable section

variable {κ : Type} [DecidableEq κ] {A : Type} [AddCommGroup A]
  {X : κ → Type} [∀ i, AddCommGroup (X i)]
  {H : Slot κ → Type} [∀ s, AddCommGroup (H s)]
  {P : (∀ s, H s) → A} {F : ∀ s, (∀ i, X i) → H s}

variable [Fintype A] [∀ i, Fintype (X i)] {f : (∀ i, X i) → A}

def kernel (hf : ∀ i, LinearAt (input i) f) (i : κ) : AddSubgroup (X i) :=
  radical (dual_phase hf) (some i)

lemma mem_kernel (hf : ∀ i, LinearAt (input i) f) {i : κ} {a : X i} :
    a ∈ kernel hf i ↔ ∀ x, f (atSlot i x a) = 0 := by
  have h : ∀ z : ∀ j, Aug X A j, dual f (atSlot (some i) z a) =
      probe z (f (atSlot i (part z) a)) := by
    intro z
    have he : part (atSlot (some i) z a) = atSlot i (part z) a := by
      funext j
      by_cases hij : i = j
      · subst j; simp [part,atSlot,input]
      simp [part,atSlot,input,hij]
    unfold dual
    rw [he]
    rfl
  change (∀ z, dual f (atSlot (some i) z a) = 1) ↔ _
  simp only [h]
  constructor
  · intro ha x
    apply AddChar.doubleDualEmb_injective
    apply AddChar.ext
    intro χ
    rw [AddChar.doubleDualEmb_apply,AddChar.doubleDualEmb_apply,AddChar.map_zero_eq_one]
    exact ha (join χ x)
  · intro ha z
    rw [ha,AddChar.map_zero_eq_one]

lemma extra_trivial (hf : ∀ i, LinearAt (input i) f)
    (hsp : AddSubgroup.closure (range f) = ⊤) :
    radical (dual_phase hf) none = ⊥ := by
  refine eq_bot_iff.mpr ?_
  intro χ hχ
  let ψ : AddChar A ℂ := χ
  change ψ = (0 : AddChar A ℂ)
  apply AddChar.ext
  intro a
  rw [AddChar.zero_apply]
  have ha : a ∈ AddSubgroup.closure (range f) := hsp.symm ▸ AddSubgroup.mem_top _
  refine AddSubgroup.closure_induction (p := fun b _ => ψ b = 1)
    ?_ (AddChar.map_zero_eq_one _) ?_ ?_ ha
  · rintro _ ⟨x,rfl⟩
    have hv : atSlot none (join (0 : AddChar A ℂ) x) χ = join χ x := by
      funext i;cases i <;> simp [atSlot,input,join]
    have hb : dual f (atSlot none (join (0 : AddChar A ℂ) x) χ) = 1 :=
      hχ (join (0 : AddChar A ℂ) x)
    rw [hv] at hb
    exact hb
  · intro b c _ _ hb hc;rw [AddChar.map_add_eq_mul,hb,hc,one_mul]
  · intro b _ hb;rw [AddChar.map_neg_eq_inv,hb,inv_one]

lemma extra_index (hf : ∀ i, LinearAt (input i) f)
    (hsp : AddSubgroup.closure (range f) = ⊤) :
    (radical (dual_phase hf) none).index = Nat.card A := by
  rw [extra_trivial hf hsp,AddSubgroup.index_bot]
  change Nat.card (AddChar A ℂ) = Nat.card A
  rw [Nat.card_eq_fintype_card,Nat.card_eq_fintype_card,AddChar.card_eq]

end
end BiasRigidity
