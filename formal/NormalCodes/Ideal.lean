import NormalCodes.Rectangle

/-! # Automatic additivity for ideal schemes -/
namespace NormalCodes.Sharing
universe u

variable {J G : Type*} [Group G] {X : J → Type u} [∀ j, Group (X j)]
variable {d : J} {Γ : Set (Set J)} {f : ∀ j, G →* X j}

/-- Each participant is essential, and there is a qualified coalition
with at least two essential members. In particular the usual hypotheses
(no redundant participant, no singleton qualified set) suffice, when
there is at least one participant. -/
structure Ideal (d : J) (Γ : Set (Set J)) (f : ∀ j, G →* X j) : Prop where
  perfect : Perfect d Γ (fun j => f j)
  onto : Function.Surjective (f d)
  equal : ∀ j, Nat.card (X d) = Nat.card (X j)
  essential : ∀ i, i ≠ d → ∃ S : Set J, d ∉ S ∧ S ∈ Γ ∧ S \ {i} ∉ Γ
  pair : ∃ (S : Set J) (i j : J), d ∉ S ∧ S ∈ Γ ∧ S \ {i} ∉ Γ ∧ S \ {j} ∉ Γ ∧ i ≠ j

def Slice (f : ∀ j, G →* X j) (S : Set J) (i : J) (x : G) : Prop :=
  ∀ j ∈ S, j ≠ i → f j x = 1

theorem Slice.mul {S : Set J} {i : J} {x y : G} (hx : Slice f S i x) (hy : Slice f S i y) :
    Slice f S i (x * y) := by
  intro j hj hji
  rw [map_mul, hx j hj hji, hy j hj hji, one_mul]

namespace Ideal

variable (h : Ideal d Γ f) {S : Set J} {i j : J}
include h

lemma singleton_lift (hd : d ∉ S) (hi : S \ {i} ∉ Γ) (a : X d) :
    ∃ x, f d x = a ∧ Slice f S i x := by
  obtain ⟨y,rfl⟩ := h.onto a
  obtain ⟨x,hx,hx'⟩ := (h.perfect (S \ {i}) (fun h' => hd h'.1)).2 hi y 1
  exact ⟨x,hx,fun j hj hji => (hx' j ⟨hj,hji⟩).trans (map_one _)⟩

/-- On the slice on which all other members of S are at the identity,
an essential share is isomorphic to the secret. -/
theorem slice_equiv [∀ j, Finite (X j)] (hd : d ∉ S) (hq : S ∈ Γ) (hi : S \ {i} ∉ Γ) :
    ∃ σ : X d ≃* X i, ∀ x, Slice f S i x → f i x = σ (f d x) := by
  choose t ht hu using h.singleton_lift hd hi
  let a : X d → X i := fun s => f i (t s)
  have uniq (x y : G) (hx : Slice f S i x) (hy : Slice f S i y) (he : f i x = f i y) :
      f d x = f d y := by
    apply (h.perfect S hd).1 hq
    intro j hj
    by_cases hji : j = i
    · subst j; exact he
    · exact (hx _ hj hji).trans (hy _ hj hji).symm
  have bi : Function.Bijective a := by
    refine (Nat.bijective_iff_injective_and_card a).mpr ⟨?_,h.equal i⟩
    intro s u he
    simpa only [ht] using uniq _ _ (hu s) (hu u) he
  have graph (x : G) (hx : Slice f S i x) : f i x = a (f d x) := by
    obtain ⟨s,hs⟩ := bi.surjective (f i x)
    have he : f d x = s := (uniq _ _ hx (hu s) hs.symm).trans (ht s)
    rwa [he,eq_comm]
  refine ⟨{ toEquiv := Equiv.ofBijective a bi, map_mul' := ?_ },graph⟩
  intro s u
  change a (s * u) = f i (t s) * f i (t u)
  rw [← map_mul, graph _ ((hu s).mul (hu u)), map_mul, ht, ht]

variable {G' : Type*} [Group G'] {Y : J → Type*} [∀ j, Group (Y j)]
variable {g : ∀ j, G' →* Y j} (k : Ideal d Γ g)
variable (m : ∀ j, X j → Y j) (h1 : ∀ j, m j 1 = 1)
variable (hm : ∀ x, ∃ z, ∀ j, g j z = m j (f j x))
include k h1 hm

/-- The two independent slices of a qualified coalition force the
identity-preserving map between the tables to be multiplicative
on the dealer, even when the coordinate maps are initially just functions. -/
theorem dealer_mul (a b : X d) : m d (a * b) = m d a * m d b := by
  obtain ⟨S,i,j,hd,hq,hi,hj,hij⟩ := h.pair
  obtain ⟨x,hx,hxi⟩ := h.singleton_lift hd hi a
  obtain ⟨y,hy,hyj⟩ := h.singleton_lift hd hj b
  obtain ⟨z,hz⟩ := hm (x * y)
  obtain ⟨u,hu⟩ := hm x
  obtain ⟨v,hv⟩ := hm y
  have he : g d z = g d (u * v) := by
    apply (k.perfect S hd).1 hq
    intro t ht
    change g t z = g t (u * v)
    rw [hz,map_mul,map_mul,hu,hv]
    by_cases hti : t = i
    · rw [hyj t ht (hti.symm ▸ hij : t ≠ j),h1,mul_one,mul_one]
    · rw [hxi t ht hti,h1,one_mul,one_mul]
  rwa [hz,map_mul,map_mul,hu,hv,hx,hy] at he

theorem automatic [∀ j, Finite (X j)] [∀ j, Finite (Y j)] (i : J) (a b : X i) :
    m i (a * b) = m i a * m i b := by
  by_cases hid : i = d
  · subst i
    exact h.dealer_mul k m h1 hm a b
  obtain ⟨S,hd,hq,hi⟩ := h.essential i hid
  obtain ⟨σ,hσ⟩ := h.slice_equiv hd hq hi
  obtain ⟨τ,hτ⟩ := k.slice_equiv hd hq hi
  have ht (x : X d) : m i (σ x) = τ (m d x) := by
    obtain ⟨u,hu,hui⟩ := h.singleton_lift hd hi x
    obtain ⟨z,hz⟩ := hm u
    have hzi : Slice g S i z := by
      intro j hj hji
      rw [hz,hui j hj hji,h1]
    have he := hτ z hzi
    rwa [hz,hz, hσ u hui,hu] at he
  obtain ⟨x,rfl⟩ := σ.surjective a
  obtain ⟨y,rfl⟩ := σ.surjective b
  rw [← map_mul,ht,ht,ht,h.dealer_mul k m h1 hm,map_mul]

end Ideal

/-- A complete criterion for ideal schemes, in particular at prime-power
secret size (Ghasemi et al., Question 6.6). -/
theorem Ideal.criterion [∀ j, Finite (X j)] (h : Ideal d Γ f) :
    Rectangle d (fun j => f j) ↔ HasProjector d f := by
  refine ⟨?_,HasProjector.rectangle⟩
  rintro ⟨Y,Z,e,hY,hZ,hcl⟩
  let m := fun j (x : X j) => mix (e j) x 1
  have h1 : ∀ j, m j 1 = 1 := fun j => mix_self _ _
  have hm (x : G) : ∃ z, ∀ j, f j z = m j (f j x) := by
    obtain ⟨z,hz⟩ := hcl x 1
    exact ⟨z,fun j => by simpa [m] using hz j⟩
  let E : ∀ j, X j →* X j := fun j => {
    toFun := m j
    map_one' := h1 j
    map_mul' := h.automatic h m h1 hm j }
  refine ⟨E,?_,hm,?_,?_⟩
  · intro j x
    change m j (m j x) = m j x
    simp [m,mix]
  · obtain ⟨y,hy⟩ := exists_ne ((e d) 1).1
    refine ⟨(e d).symm (y, ((e d) 1).2),fun he => hy ?_⟩
    change m d _ = 1 at he
    simpa [m,mix] using congrArg (fun x => (e d x).1) he
  · obtain ⟨z,hz⟩ := exists_ne ((e d) 1).2
    refine ⟨(e d).symm (((e d) 1).1,z),fun he => hz ?_⟩
    change m d _ = _ at he
    simpa [m,mix] using congrArg (fun x => (e d x).2) he.symm

end NormalCodes.Sharing
