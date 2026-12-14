import MatchTPP.Reduction

/-! Arbitrary finite groups with abelian or nonabelian derived subgroup.
    The governing target is the fixed group for the conjugation action. -/
noncomputable section
namespace MatchTPP
open QuadraticTPP DigitTPP Subgroup
open scoped commutatorElement
variable {G I J K : Type*} [Group G] [Finite G] [Finite I] [Finite J] [Finite K]

def central (G : Type*) [Group G] := centralizer (commutator G : Set G)
instance normal : (central G).Normal := by unfold central; infer_instance

def fixed (G : Type*) [Group G] : Layer (central G) where
  W := ((commutator G) ⊓ center G).subgroupOf (central G)
  hi := fun {_} ha => mem_center_iff.mpr fun y =>
    Subtype.ext (mem_center_iff.mp (mem_subgroupOf.mp ha).2 y.val)
  lo := fun x y => mem_subgroupOf.mpr ⟨commutator_mem_commutator (mem_top _) (mem_top _),
    commutator_centralizer_commutator_le_center G (commutator_mem_commutator x.property y.property)⟩

omit [Finite G] in
theorem fixed_card : Nat.card (fixed G).W = Nat.card (commutator G ⊓ center G : Subgroup G) :=
  ClassThree.within_of_le (inf_le_right.trans (center_le_centralizer _))

omit [Finite G] [Finite I] in
def slice (A : Subgroup G) [A.Normal] (x : I → G) (a : G) :=
  {i // QuotientGroup.mk' A (x i) = QuotientGroup.mk' A a}

lemma broad (A : Subgroup G) [A.Normal] (x : I → G) :
    ∃ a, Nat.card I ≤ A.index * Nat.card (slice A x a) := by
  obtain ⟨q,hq⟩ := largest (QuotientGroup.mk' A ∘ x)
  obtain ⟨a,rfl⟩ := QuotientGroup.mk'_surjective A q
  exact ⟨a,hq⟩

def inside (A : Subgroup G) [A.Normal] (x : I → G) (a : G) (i : slice A x a) : A :=
  ⟨x i.val / a,QuotientGroup.eq_iff_div_mem.mp i.property⟩

variable {x : I → G} {y : J → G} {z : K → G} (h : UniqueTriple x y z)
omit [Finite G] [Finite I] [Finite J] [Finite K] in
include h in
lemma slice_triple (A : Subgroup G) [A.Normal] (a b c : G) :
    UniqueTriple (inside A x a) (inside A y b) (inside A z c) := by
  intro i i' j j' k k' e
  have h1 := congrArg Subtype.val e
  simp only [coe_mul,coe_inv,coe_one,inside,div_eq_mul_inv,mul_inv_rev,inv_inv,
    ← mul_assoc] at h1
  have redo : x i.val * (x i'.val)⁻¹ * (y j.val * (y j'.val)⁻¹) *
      (z k.val * (z k'.val)⁻¹) = 1 := by
    rw [← h1];group
  obtain ⟨h₁,h₂,h₃⟩ := h _ _ _ _ _ _ redo
  exact ⟨Subtype.ext h₁,Subtype.ext h₂,Subtype.ext h₃⟩

include h in
theorem all_groups (p : ℕ) [Fact p.Prime] {A : Type*} [Fintype A]
    (g : A → Additive (fixed G).W) (a : A → ℕ) (order : ∀ j, (p^(a j)) • g j = 0)
    (gen : ∀ w, ∃ r : A → ℕ, ∑ t, r t • g t = w) :
    let D := ∑ j, (p ^ a j - 1)
    let n := 2 * Group.rank (central G ⧸ center (central G))
    Nat.card I * Nat.card J * Nat.card K ≤
      Nat.card G * (central G).index ^ 2 * (n+D).choose D := by
  obtain ⟨a₁,h₁⟩ := broad (central G) x
  obtain ⟨a₂,h₂⟩ := broad (central G) y
  obtain ⟨a₃,h₃⟩ := broad (central G) z
  have hs := slice_triple h (central G) a₁ a₂ a₃
  letI : Finite (slice (central G) x a₁) := Subtype.finite
  letI : Finite (slice (central G) y a₂) := Subtype.finite
  letI : Finite (slice (central G) z a₃) := Subtype.finite
  have le := (polynomial (fixed G) hs p g a order gen).1
  apply (Nat.mul_le_mul (Nat.mul_le_mul h₁ h₂) h₃).trans
  rw [← (central G).index_mul_card]
  convert (Nat.mul_le_mul_left ((central G).index ^ 3) le) using 1 <;> ring

end MatchTPP
