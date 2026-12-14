import BiasRigidity.Vector

/-! Both the essential input sizes and the order of the subgroup generated
by the values are bounded, without any constraint on the ambient output. -/
namespace BiasRigidity
open Set Filter Topology BiasSpectrum
open scoped BigOperators Classical
noncomputable section

variable {κ : Type} [DecidableEq κ] {A : Type} [AddCommGroup A]
  {X : κ → Type} [∀ i, AddCommGroup (X i)]
  {H : Slot κ → Type} [∀ s, AddCommGroup (H s)]
  {P : (∀ s, H s) → A} {F : ∀ s, (∀ i, X i) → H s}

variable {f : (∀ i, X i) → A}

def reduce (f : (∀ i, X i) → A) (x : ∀ i, X i) : AddSubgroup.closure (range f) :=
  ⟨f x,AddSubgroup.subset_closure (mem_range_self x)⟩

omit [DecidableEq κ] [∀ i, AddCommGroup (X i)] in
lemma reduce_generates (f : (∀ i, X i) → A) :
    AddSubgroup.closure (range (reduce f)) = ⊤ := by
  apply top_unique
  rintro ⟨x,hx⟩ _
  refine AddSubgroup.closure_induction
    (p:=fun a ha => (⟨a,ha⟩ : AddSubgroup.closure (range f)) ∈
      AddSubgroup.closure (range (reduce f))) ?_ ?_ ?_ ?_ hx
  · rintro _ ⟨y,rfl⟩
    exact AddSubgroup.subset_closure (mem_range_self (f:=reduce f) y)
  · exact AddSubgroup.zero_mem _
  · intro _ _ _ _ ha hb;exact AddSubgroup.add_mem _ ha hb
  · intro _ _ ha;exact AddSubgroup.neg_mem _ ha

lemma reduce_linear (hf : ∀ i, LinearAt (input i) f) :
    ∀ i, LinearAt (input i) (reduce f) :=
  fun i x y z => Subtype.ext (hf i x y z)

variable [Fintype κ]

omit [∀ i, AddCommGroup (X i)] in
lemma reduce_mean [∀ i, Fintype (X i)] (f : (∀ i, X i) → A) :
    (𝔼 x, @ite ℝ (reduce f x = 0) (Classical.propDecidable _) 1 0) = 𝔼 x, if f x = 0 then (1:ℝ) else 0 := by
  have e : ∀ x, reduce f x = 0 ↔ f x = 0 :=
    fun _ => ⟨fun h => congrArg Subtype.val h,fun h => Subtype.ext h⟩
  simp only [e]

theorem vector_rigidity [Nonempty κ] {a : ℝ} (ha : 0 < a) :
    ∃ B : ℕ, ∀ (Y : κ → Type) [∀ i, AddCommGroup (Y i)] [∀ i, Fintype (Y i)]
      (G : Type) [AddCommGroup G] [Fintype G] (g : (∀ i, Y i) → G)
      (hg : ∀ i, LinearAt (input i) g),
      (𝔼 x, if g x = 0 then (1:ℝ) else 0) = a →
        Nat.card (AddSubgroup.closure (range g)) ≤ B ∧ ∀ i, (kernel hg i).index ≤ B := by
  obtain ⟨B,hB⟩ := phase_rigidity (κ:=Option κ)
    (by have := Fintype.card_pos (α:=κ);rw [Fintype.card_option];omega) ha
  refine ⟨B,?_⟩
  intro Y _ _ G _ _ g hg h
  constructor
  · rw [←extra_index (reduce_linear hg) (reduce_generates g)]
    exact hB _ _ (dual_phase (reduce_linear hg)) ((dual_bias _).trans
      ((reduce_mean g).trans h)) none
  · exact fun i => hB _ _ (dual_phase hg) ((dual_bias g).trans h) (some i)

#print axioms vector_rigidity

end
end BiasRigidity
