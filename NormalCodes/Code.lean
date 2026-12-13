import NormalCodes.Category

/-!
# Simultaneous alphabet relabelling

For a family of observations of a uniform group element by homomorphisms, the
code itself (not just its entropy vector) splits by primes under independent
relabelings of the used symbols.
-/

namespace NormalCodes

variable {G : Type*} [Group G] {B : Type*} [Group B]
variable (A : ∀ i : Primes G, Sylow i.val G)

abbrev Symbol (f : G →* B) :=
  ∀ i, (f.comp (A i).toSubgroup.subtype).range

def letters (f : G →* B) (x : ∀ i, (A i).toSubgroup) : Symbol A f :=
  fun i => (f.comp (A i).toSubgroup.subtype).rangeRestrict (x i)

lemma letters_surjective (f : G →* B) : Function.Surjective (letters A f) := by
  intro y
  choose x hx using fun i => (f.comp (A i).toSubgroup.subtype).rangeRestrict_surjective (y i)
  exact ⟨x,funext hx⟩

lemma range_eq_iff (f : G →* B) (a b : G) :
    f.rangeRestrict a = f.rangeRestrict b ↔ a⁻¹ * b ∈ f.ker := by
  rw [Subtype.ext_iff, MonoidHom.mem_ker, map_mul, map_inv, inv_mul_eq_one]
  rfl

/-- A single relabeling of the words with an independent alphabet bijection
at every site. Symbols not occurring in the code are discarded. -/
theorem word_factor [Finite G] {J : Type*} {X : J → Type*}
    [∀ j, Group (X j)] (f : ∀ j, G →* X j) :
    ∃ (e : (∀ i, (A i).toSubgroup) ≃ G)
      (d : ∀ j, Symbol A (f j) ≃ (f j).range),
      ∀ j x, d j (letters A (f j) x) = (f j).rangeRestrict (e x) := by
  obtain ⟨e,he⟩ := simultaneous A
  have aux (j : J) := by
    apply descend (letters A (f j)) (f j).rangeRestrict (letters_surjective A (f j))
      (f j).rangeRestrict_surjective e
    intro x y
    rw [range_eq_iff, he (f j).ker inferInstance, funext_iff]
    exact forall_congr' fun i =>
      (range_eq_iff ((f j).comp (A i).toSubgroup.subtype) (x i) (y i)).symm
  choose d hd using aux
  exact ⟨e,d,hd⟩

end NormalCodes
