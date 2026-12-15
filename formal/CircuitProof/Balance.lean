import CircuitProof.Fan
import CircuitProof.Classification

/-! Eliminate admits exactly the requests supported by one parity
dependence, regardless of colours and orientations. -/
open MarkedComplexity MarkedComplexity.Deduction
open Finset
namespace CircuitProof
noncomputable section
open scoped Classical

variable {O D E H : Datum} {a : Track O D} {γ : Track D E}

variable {C J : Type} [Fintype C] [Fintype J] {X : Type} {B : J → X → F}
  {M : Set J} {f : J → C} {b : J → Bool}

def Balance (B : J → X → F) (M : Set J) : Prop := ∃ S, M ⊆ S ∧ Rel B S

lemma bit_sign (p : Bool) (z : F) : sgn p z = z := by
  revert p z
  decide

theorem balance_of_extra (z : X) (hz : ∀ j, B j z = 0)
    (h : Extra (ask B M f b)) : Balance B M := by
  have e : Exact (circ C) (fun _ (w : Fin 1 → F) ↦ w 0) := by
    intro x y
    exact (x 0).property.trans (y 0).property.symm
  obtain ⟨g,ge,m⟩ := extra_sound h 1 F _ e
  let u (j : J) (v : F) := g j (fun _ ↦ v)
  refine ⟨support u,?_,support_rel z hz u (fun x y ↦ ge (fun _ ↦ x) (fun _ ↦ y))⟩
  intro j hj
  obtain ⟨eq,w⟩ := m j _ _ ⟨hj,rfl,rfl⟩
  have q : ∀ v, u j v = v := fun v ↦ (w (fun _ ↦ v)).trans (bit_sign _ v)
  exact show u j 1 ≠ u j 0 by simp [q]

theorem extra_of_balance (size : 3 ≤ Fintype.card C) (h : Balance B M) :
    Extra (ask B M f b) := by
  obtain ⟨S,sub,rel⟩ := h
  let r : Track (circ S) (binary B) := fun j i p ↦ i.val = j ∧ p = false
  have m : Morph (circ S) (binary B) r := by
    refine ⟨fun i ↦ some i.val,fun x ↦ ⟨_,rel_sum rel x⟩,fun _ _ ↦ id,?_,?_,?_⟩
    · intro i j eq
      obtain rfl := Option.some.inj eq
      exact fun _ ↦ rfl
    · intro _ eq
      contradiction
    · rintro j i _ ⟨rfl,rfl⟩
      exact ⟨rfl,rfl,fun k hk ↦ Subtype.ext (Option.some.inj hk),rfl,rfl⟩
  have q := extra_paint (f := fun j : S ↦ f j.val) (b := fun j ↦ b j.val) size
  apply (q.trans (.ordinary (.morph m))).forget
  rintro j _ _ ⟨hj,rfl,rfl⟩
  exact ⟨⟨j,sub hj⟩,b j,false,⟨rfl,rfl⟩,⟨rfl,rfl⟩,(Bool.xor_false _).symm⟩

theorem extra_iff (size : 3 ≤ Fintype.card C) (z : X) (hz : ∀ j, B j z = 0) :
    Extra (ask B M f b) ↔ Balance B M :=
  ⟨balance_of_extra z hz,extra_of_balance size⟩

def near (C : Type) [Fintype C] [Inhabited C] :
    Track (circ C) (binary (readout (Option C))) :=
  ask (readout (Option C)) (Set.range some) (fun j ↦ j.getD default) (fun _ ↦ false)

theorem one_more (C : Type) [Fintype C] [Inhabited C] (size : 3 ≤ Fintype.card C) :
    Extra (near C) ∧ ¬ Proves (near C) := by
  constructor
  · apply extra_of_balance size
    refine ⟨Set.univ,Set.subset_univ _,fun x ↦ ?_⟩
    simpa only [Set.mem_univ,if_true] using (show ∑ i, x.val i = 0 from x.property)
  · exact missing (some default) ⟨default,rfl⟩ none (by simp)
      (fun i ↦ ⟨some i,⟨i,rfl⟩,rfl⟩)

theorem separation : Extra (near (Fin 3)) ∧ ¬ Proves (near (Fin 3)) :=
  one_more _ (by decide)

end
end CircuitProof
