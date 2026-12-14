import NormalCodes.Reflexive

/-! # Matching the complete collision pattern by primary coordinates -/
namespace NormalCodes
open Subgroup

section Counting

variable {X Y J : Type*} [Finite X] [Finite Y]

private def avoid (f : X → J → Prop) (S T : Set J) : Set X :=
  {x | (∀ j ∈ S, f x j) ∧ (∀ j ∈ T, ¬f x j)}

private lemma partition (f : X → J → Prop) (S T : Set J) (j : J) :
    (avoid f (insert j S) T).ncard + (avoid f S (insert j T)).ncard =
      (avoid f S T).ncard := by
  have h := Set.ncard_inter_add_ncard_diff_eq_ncard (avoid f S T) {x | f x j}
  convert h using 2
  · apply congrArg Set.ncard
    ext x
    simp only [avoid, Set.mem_setOf_eq, Set.mem_inter_iff, Set.forall_mem_insert]
    tauto
  · apply congrArg Set.ncard
    ext x
    simp only [avoid, Set.mem_setOf_eq, Set.mem_diff, Set.forall_mem_insert]
    tauto

private theorem collision_counts (f : X → J → Prop) (g : Y → J → Prop)
    (h : ∀ S : Set J, {x | ∀ j ∈ S, f x j}.ncard = {y | ∀ j ∈ S, g y j}.ncard)
    (S : Set J) (T : Finset J) :
    (avoid f S ↑T).ncard = (avoid g S ↑T).ncard := by
  classical
  induction T using Finset.induction_on generalizing S with
  | empty => simpa [avoid] using h S
  | @insert i T hi ih =>
    rw [Finset.coe_insert]
    have hf := partition f S (↑T) i
    have hg := partition g S (↑T) i
    rw [ih,ih] at hf
    exact Nat.add_left_cancel (hf.trans hg.symm)

end Counting

section Patterns
variable {G I : Type*} [Group G] {R : Subgroup (I → G)}
variable (P : ∀ p : Primes G, Sylow p.val G)

private def tested (R : Subgroup (I → G)) (S : Set (I × I)) : Subgroup (I → G) where
  carrier := {x | x ∈ R ∧ ∀ j ∈ S, x j.1 = x j.2}
  one_mem' := ⟨R.one_mem,fun _ _ => rfl⟩
  mul_mem' h k := ⟨R.mul_mem h.1 k.1,fun j hj => congrArg₂ (· * ·) (h.2 j hj) (k.2 j hj)⟩
  inv_mem' h := ⟨R.inv_mem h.1,fun j hj => congrArg Inv.inv (h.2 j hj)⟩

abbrev Samples (R : Subgroup (I → G)) (P : ∀ p : Primes G, Sylow p.val G) :=
  ∀ p, portion R (P p).toSubgroup

def sampleAt (z : Samples R P) (i : I) : ∀ p, (P p).toSubgroup :=
  fun p => ⟨(z p).val.val i,(z p).property i⟩

private def sheet (R : Subgroup (I → G)) (S : Set (I × I)) :
    {x : R | ∀ j ∈ S, x.val j.1 = x.val j.2} ≃ tested R S where
  toFun x := ⟨x.val.val,x.val.property,x.property⟩
  invFun x := ⟨⟨x.val,x.property.1⟩,x.property.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

private def parts (R : Subgroup (I → G)) (S : Set (I × I)) :
    {z : Samples R P | ∀ j ∈ S, sampleAt P z j.1 = sampleAt P z j.2} ≃
      Samples (tested R S) P where
  toFun z p := ⟨⟨(z.val p).val.val,(z.val p).val.property,fun j hj =>
    congrArg Subtype.val (congrFun (z.property j hj) p)⟩,(z.val p).property⟩
  invFun z := ⟨fun p => ⟨⟨(z p).val.val,(z p).val.property.1⟩,(z p).property⟩,
    fun j hj => funext fun p => Subtype.ext ((z p).val.property.2 j hj)⟩
  left_inv _ := rfl
  right_inv _ := rfl

variable [Finite G] [Finite I]

theorem Reflexive.collision (hr : Reflexive R) (S : Set (I × I)) :
    {x : R | ∀ j ∈ S, x.val j.1 = x.val j.2}.ncard =
      {z : Samples R P | ∀ j ∈ S, sampleAt P z j.1 = sampleAt P z j.2}.ncard := by
  have hr' : Reflexive (tested R S) := fun g => ⟨hr g,fun _ _ => rfl⟩
  exact (Nat.card_congr (sheet R S)).trans
    ((hr'.size P).symm.trans (Nat.card_congr (parts P R S)).symm)

/-- The entire equality relation on entries of a word, including
all required inequalities, can be realized on the primary side. -/
theorem Reflexive.pattern (hr : Reflexive R) (x : R) :
    ∃ z : Samples R P, ∀ i j, sampleAt P z i = sampleAt P z j ↔ x.val i = x.val j := by
  classical
  letI := Fintype.ofFinite I
  let S := {j : I × I | x.val j.1 = x.val j.2}
  let T := Sᶜ.toFinset
  let f (x : R) (j : I × I) := x.val j.1 = x.val j.2
  let g (z : Samples R P) (j : I × I) := sampleAt P z j.1 = sampleAt P z j.2
  have h := collision_counts f g (hr.collision P) S T
  have hp : 0 < (avoid f S ↑T).ncard := by
    exact (Set.ncard_pos (Set.toFinite _)).mpr ⟨x,fun _ h => h,fun j hj => (Set.mem_toFinset.mp hj)⟩
  rw [h] at hp
  obtain ⟨z,hz,hz'⟩ := (Set.ncard_pos (Set.toFinite _)).mp hp
  refine ⟨z,fun i j => ⟨?_,fun he => hz (i,j) he⟩⟩
  intro he
  by_contra hn
  exact hz' (i,j) (Set.mem_toFinset.mpr hn) he

end Patterns
end NormalCodes
