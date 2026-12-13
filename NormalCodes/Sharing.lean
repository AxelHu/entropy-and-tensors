import NormalCodes.Code

/-!
# Perfect homomorphic secret sharing

This file uses the support criterion for a perfect scheme on a uniform
subgroup: on every qualified coalition the shares determine the secret,
and on every other coalition all pairs of feasible secret and share values
are feasible. No ideality hypothesis is imposed.
-/

namespace NormalCodes
namespace Sharing

variable {J U V W : Type*} {X Y Z : J → Type*}

/-- Support form of perfect reconstruction and perfect privacy.
`d` is the dealer and `Γ` the qualified coalitions. -/
def Perfect (d : J) (Γ : Set (Set J)) (f : ∀ j, U → X j) : Prop :=
  ∀ S : Set J, d ∉ S →
    (S ∈ Γ → ∀ x y, (∀ j ∈ S, f j x = f j y) → f d x = f d y) ∧
    (S ∉ Γ → ∀ x y, ∃ z, f d z = f d x ∧ ∀ j ∈ S, f j z = f j y)

/-- Splitting the input and relabelling each coordinate, including the
secret, turns the table into a Cartesian product. -/
def Splits (f : ∀ j, U → X j) (g : ∀ j, V → Y j) (h : ∀ j, W → Z j) : Prop :=
  ∃ (e : U ≃ V × W) (a : ∀ j, X j ≃ Y j × Z j),
    ∀ j x, a j (f j x) = (g j (e x).1, h j (e x).2)

variable {f : ∀ j, U → X j} {g : ∀ j, V → Y j} {h : ∀ j, W → Z j}
variable {d : J} {Γ : Set (Set J)}

theorem Splits.swap (s : Splits f g h) : Splits f h g := by
  obtain ⟨e,a,he⟩ := s
  refine ⟨e.trans (Equiv.prodComm _ _),fun j => (a j).trans (Equiv.prodComm _ _),?_⟩
  intro j x
  rw [Equiv.trans_apply, he]
  rfl

theorem Splits.left [Nonempty W] (s : Splits f g h) (hp : Perfect d Γ f) : Perfect d Γ g := by
  obtain ⟨e,a,he⟩ := s
  obtain ⟨w⟩ : Nonempty W := inferInstance
  intro S hS
  have proj (j : J) (x y : U) (hxy : f j x = f j y) : g j (e x).1 = g j (e y).1 := by
    have h' := congrArg (a j) hxy
    rw [he, he] at h'
    exact congrArg Prod.fst h'
  constructor
  · intro hq x y hxy
    have hn : f d (e.symm (x,w)) = f d (e.symm (y,w)) := by
      apply (hp S hS).1 hq
      intro j hj
      apply (a j).injective
      rw [he,he, e.apply_symm_apply, e.apply_symm_apply, hxy j hj]
    simpa using proj d _ _ hn
  · intro hu x y
    obtain ⟨z,hz,hz'⟩ := (hp S hS).2 hu (e.symm (x,w)) (e.symm (y,w))
    refine ⟨(e z).1, ?_, ?_⟩
    · simpa using proj d _ _ hz
    · intro j hj
      simpa using proj j _ _ (hz' j hj)

variable {G : Type*} [Group G] {B : Type*} [Group B]
variable (A : ∀ i : Primes G, Sylow i.val G) (P : Primes G → Prop)

/-- The input for an arbitrary collection of primes. -/
abbrev Source := ∀ i : Subtype P, (A i.val).toSubgroup

/-- Its alphabet at the coordinate specified by a homomorphism. -/
abbrev Alphabet (u : G →* B) :=
  ∀ i : Subtype P, (u.comp (A i.val).toSubgroup.subtype).range

/-- The factors remain homomorphic. -/
def part (u : G →* B) : Source A P →* Alphabet A P u where
  toFun x i := (u.comp (A i.val).toSubgroup.subtype).rangeRestrict (x i)
  map_one' := funext fun i => map_one (u.comp (A i.val).toSubgroup.subtype).rangeRestrict
  map_mul' x y := funext fun i => map_mul
    (u.comp (A i.val).toSubgroup.subtype).rangeRestrict (x i) (y i)

theorem part_onto (u : G →* B) : Function.Surjective (part A P u) := by
  intro y
  choose x hx using fun i : Subtype P => (u.comp (A i.val).toSubgroup.subtype).rangeRestrict_surjective (y i)
  refine ⟨x,?_⟩
  funext i
  exact hx i

private noncomputable def ontoRange (u : G →* B) (h : Function.Surjective u) : u.range ≃ B :=
  Equiv.ofBijective (fun z => z.val) ⟨Subtype.val_injective,fun y => ⟨⟨y,h y⟩,rfl⟩⟩

variable [∀ j, Group (X j)] [Finite G]

theorem primary_split (u : ∀ j, G →* X j) (hu : ∀ j, Function.Surjective (u j)) :
    Splits (fun j => u j) (fun j => part A P (u j))
      (fun j => part A (fun q => ¬P q) (u j)) := by
  classical
  obtain ⟨e,a,h⟩ := word_factor A u
  refine ⟨e.symm.trans (Equiv.piEquivPiSubtypeProd P _),
    fun j => (((a j).trans (ontoRange (u j) (hu j))).symm).trans
      (Equiv.piEquivPiSubtypeProd P _),?_⟩
  intro j x
  obtain ⟨z,rfl⟩ := e.surjective x
  have hh : u j (e z) = ((a j).trans (ontoRange (u j) (hu j))) (letters A (u j) z) :=
    congrArg Subtype.val (h j z).symm
  simp only [Equiv.trans_apply, e.symm_apply_apply]
  rw [hh, Equiv.symm_apply_apply]
  rfl

/-- Every prime contributes exactly the corresponding primary part of
the alphabet size. -/
theorem card_part (u : G →* B) (hu : Function.Surjective u)
    {r s : ℕ} (h : Nat.card B = r * s) (hr : r ≠ 0) (hs : s ≠ 0)
    (hrs : Nat.Coprime r s) :
    Nat.card (Alphabet A (fun i => i.val ∣ r) u) = r := by
  classical
  haveI : Finite B := Finite.of_surjective u hu
  let I := {i : Primes G // i.val ∣ r}
  let v : I → ℕ := fun i => i.val.val
  have hinj : Function.Injective v :=
    fun _ _ h' => Subtype.ext (Subtype.ext h')
  let t : ℕ → ℕ := fun q => q ^ r.factorization q
  have hcard (i : I) :
      Nat.card (u.comp (A i.val).toSubgroup.subtype).range = t (v i) := by
    haveI : Fact (v i).Prime := ⟨Nat.prime_of_mem_primeFactors i.val.property⟩
    have hn : ¬ v i ∣ s := fun hd => (Fact.out : (v i).Prime).ne_one
      ((Nat.Coprime.coprime_dvd_left i.property hrs).eq_one_of_dvd hd)
    rw [MonoidHom.range_comp, Subgroup.range_subtype]
    have h' := (Sylow.mapSurjective (p := v i) hu (A i.val)).card_eq_multiplicity
    unfold t
    rw [h, Nat.factorization_mul hr hs, Finsupp.add_apply,
      Nat.factorization_eq_zero_of_not_dvd hn, add_zero] at h'
    exact h'
  have hd : r ∣ Nat.card G := dvd_trans (show r ∣ Nat.card B by rw [h]; exact dvd_mul_right r s)
    (Subgroup.card_dvd_of_surjective u hu)
  have hset : Finset.univ.image v = r.primeFactors := by
    ext q
    constructor
    · intro hq
      obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hq
      exact Nat.mem_primeFactors.mpr ⟨Nat.prime_of_mem_primeFactors i.val.property,
        i.property,hr⟩
    · intro hq
      have hg := Nat.primeFactors_mono hd Nat.card_pos.ne' hq
      exact Finset.mem_image.mpr ⟨⟨⟨q,hg⟩,(Nat.mem_primeFactors.mp hq).2.1⟩,
        Finset.mem_univ _,rfl⟩
  unfold Alphabet
  rw [Nat.card_pi]
  simp_rw [hcard]
  rw [← Finset.prod_image (f := t) hinj.injOn, hset]
  exact Nat.prod_factorization_pow_eq_self hr

/-- Perfect homomorphic schemes split at every coprime factorisation of
the secret alphabet (Ghasemi et al., Question 6.4).

The witnesses are the explicit homomorphisms `part`; the prime factors of
the support order not dividing the secret size are placed on the right.
The secret and the individual shares may all be relabelled. -/
theorem coprime_split (u : ∀ j, G →* X j) (hu : ∀ j, Function.Surjective (u j))
    (hp : Perfect d Γ (fun j => u j))
    {r s : ℕ} (h : Nat.card (X d) = r * s) (hr : 1 < r) (hs : 1 < s)
    (hrs : Nat.Coprime r s) :
    ∃ P : Primes G → Prop,
      Splits (fun j => u j) (fun j => part A P (u j))
        (fun j => part A (fun q => ¬P q) (u j)) ∧
      Perfect d Γ (fun j => part A P (u j)) ∧
      Perfect d Γ (fun j => part A (fun q => ¬P q) (u j)) ∧
      Nat.card (Alphabet A P (u d)) = r ∧
      Nat.card (Alphabet A (fun q => ¬P q) (u d)) = s := by
  let T := fun q : Primes G => q.val ∣ r
  have hsplit := primary_split A T u hu
  have hcard := card_part A (u d) (hu d) h (by omega) (by omega) hrs
  refine ⟨T,hsplit,hsplit.left hp,hsplit.swap.left hp,hcard,?_⟩
  obtain ⟨_,a,_⟩ := hsplit
  apply Nat.mul_left_cancel (show 0 < r from Nat.zero_lt_one.trans hr)
  have ha := Nat.card_congr (a d)
  rw [Nat.card_prod,h,hcard] at ha
  exact ha.symm

end Sharing
end NormalCodes
