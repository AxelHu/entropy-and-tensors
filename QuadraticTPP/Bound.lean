import QuadraticTPP.Combine
import QuadraticTPP.Primary

/-! For every central layer the bounds are actually divisibilities. -/
namespace QuadraticTPP
open Subgroup
open scoped commutatorElement
variable {G : Type*} [Group G] [Finite G]

theorem Form.bound (t : Form G) (h : TPP t.X t.Y t.Z) :
    let T := Nat.card t.X * Nat.card t.Y * Nat.card t.Z
    ∃ ψ : t.W →* ℂ, T ∣ Nat.card G * Nat.card t.W ∧
      T^4 * Nat.card (t.twisted ψ) ∣ Nat.card G ^ 5 ∧ T^5 ∣ Nat.card G ^ 6 := by
  classical
  let P : ∀ p : Primes G, Sylow p.val G := fun _ => Classical.choice Sylow.nonempty
  let U (p : Primes G) := t.inside (P p).toSubgroup
  choose χ hχ using fun p : Primes G => (U p).primary (P p).isPGroup'
    (t.inheritTPP (P p).toSubgroup h)
  let ψ := t.paste P χ
  let T := Nat.card t.X * Nat.card t.Y * Nat.card t.Z
  have a : 0 < T := Nat.mul_pos (Nat.mul_pos Nat.card_pos Nat.card_pos) Nat.card_pos
  have each (p : ℕ) [Fact p.Prime] :
      part p T ≤ part p (Nat.card G * Nat.card t.W) ∧
      part p (T^4 * Nat.card (t.twisted ψ)) ≤ part p (Nat.card G ^ 5) ∧
      part p (T^5) ≤ part p (Nat.card G ^ 6) := by
    rw [part_mul p Nat.card_pos Nat.card_pos, part_mul p (pow_pos a 4) Nat.card_pos,
      part_pow, part_pow, part_pow, part_pow]
    have he : part p T = part p (Nat.card t.X) * part p (Nat.card t.Y) *
        part p (Nat.card t.Z) := by
      rw [part_mul p (Nat.mul_pos Nat.card_pos Nat.card_pos) Nat.card_pos,
        part_mul p Nat.card_pos Nat.card_pos]
    rw [he]
    by_cases hp : p ∣ Nat.card G
    · let i : Primes G := ⟨p, Nat.mem_primeFactors.mpr
        ⟨Fact.out, hp, Nat.card_pos.ne'⟩⟩
      let H := (P i).toSubgroup
      have sp (A : Subgroup G) : Nat.card (A.subgroupOf H) = part p (Nat.card A) :=
        t.toLayer.portion (P i) A
      have e : part p (Nat.card G) = Nat.card H := (P i).card_eq_multiplicity.symm
      rw [e, ← sp, ← sp, ← sp, ← sp, ← sp]
      obtain ⟨d,w,k⟩ := hχ i
      refine ⟨d, (Nat.mul_le_mul w (ClassThree.mono (t.paste_le P χ i))).trans_eq ?_, k⟩
      change Nat.card H ^ 4 * Nat.card (H ⧸ (U i).twisted (χ i)) *
        Nat.card ((U i).twisted (χ i)) = Nat.card H ^ 5
      rw [mul_assoc, ← card_eq_card_quotient_mul_card_subgroup, pow_succ _ 4]
    · have sp (A : Subgroup G) : part p (Nat.card A) = 1 := by
        simp only [part, Nat.factorization_eq_zero_of_not_dvd
          (show ¬p ∣ Nat.card A from fun ha => hp (ha.trans A.card_subgroup_dvd_card)), pow_zero]
      rw [show part p (Nat.card G) = 1 by simp [part, Nat.factorization_eq_zero_of_not_dvd hp]]
      simp [sp]
  exact ⟨ψ, by_part a (Nat.mul_pos Nat.card_pos Nat.card_pos) (fun p _ => (each p).1),
    by_part (Nat.mul_pos (pow_pos a 4) Nat.card_pos) (pow_pos Nat.card_pos 5)
      (fun p _ => (each p).2.1),
    by_part (pow_pos a 5) (pow_pos Nat.card_pos 6) (fun p _ => (each p).2.2)⟩

/-- The sharp fifth-power bound, and the refined center and commutator bounds. -/
theorem sharp_bound (hG : commutator G ≤ center G) {X Y Z : Subgroup G} (h : TPP X Y Z) :
    let T := Nat.card X * Nat.card Y * Nat.card Z
    T ∣ Nat.card G * Nat.card (commutator G) ∧
    T^4 * Nat.card (center G) ∣ Nat.card G ^ 5 ∧ T^5 ∣ Nat.card G ^ 6 := by
  have c : ∀ x y : G, ⁅x,y⁆ ∈ commutator G :=
    fun x y => commutator_le.mp (le_refl (commutator G)) x (mem_top _) y (mem_top _)
  let a : Form G := ⟨⟨commutator G, hG, c⟩, X, Y, Z⟩
  obtain ⟨χ,d,w,k⟩ := a.bound h
  have le : center G ≤ a.twisted χ := by
    intro x hx y
    have e : a.c x y = 1 := Subtype.ext (commutatorElement_eq_one_iff_commute.mpr
      (ClassThree.toCenter hx y))
    rw [e,map_one]
  exact ⟨d, (Nat.mul_dvd_mul_left _ (card_dvd_of_le le)).trans w, k⟩

end QuadraticTPP
