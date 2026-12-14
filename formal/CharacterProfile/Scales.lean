import CharacterProfile.Bridge

/-! Distribution of probe budgets and uniform removal of small scales. -/
noncomputable section
namespace CharacterProfile
open Finset PriceDigits
open scoped Classical
variable {G W : Type*} [Group G] [AddCommGroup W]

namespace Pairing
variable (b : Pairing G W) [Finite G]
theorem pressures :
    ∃ Y : W → Finset G, Y 0 = ∅ ∧ (∀ c, c ≠ 0 → c ∉ b.reach (Y c)) ∧
    ∀ c (T : Finset G), T.card < (Y c).card → c ∈ b.reach T := by
  letI : Fintype G := Fintype.ofFinite G
  have e (c : W) : ∃ T : Finset G, (c = 0 → T = ∅) ∧ (c ≠ 0 → c ∉ b.reach T) ∧
      ∀ U : Finset G, U.card < T.card → c ∈ b.reach U := by
    by_cases z : c = 0
    · subst c;exact ⟨∅,by simp⟩
    let S := univ.filter fun T => c ∉ b.reach T
    have ne : S.Nonempty := by
      refine ⟨univ,mem_filter.mpr ⟨mem_univ _,fun h => ?_⟩⟩
      have q : b.reach univ ≤ ⊥ := by
        refine (AddSubgroup.closure_le _).mpr ?_
        rintro _ ⟨x,y,hx,rfl⟩
        exact hx y (mem_univ _)
      exact z (q h)
    obtain ⟨T,hT,mn⟩ := exists_min_image S Finset.card ne
    refine ⟨T,fun h => (z h).elim,fun _ => (mem_filter.mp hT).2,fun U hU => ?_⟩
    by_contra nc
    exact (not_le_of_gt hU) (mn U (mem_filter.mpr ⟨mem_univ _,nc⟩))
  choose Y h₀ h₁ h₂ using e
  exact ⟨Y,h₀ 0 rfl,h₁,h₂⟩
end Pairing

def room (B : ℕ) := 4 * (B+1)^2

lemma plenty {B d : ℕ} (h : 0 < d / room B) :
    (B+1) * (2*(B*(d / room B) - 1) + 2*B) ≤ d - 1 := by
  have hk := Nat.div_mul_le_self d (room B)
  suffices (B+1)*(2*(B*(d / room B) - 1) + 2*B) < d / room B * room B by omega
  generalize (d / room B) = k at *
  have big : B * 1 ≤ B*k := Nat.mul_le_mul_left _ h
  calc
    _ ≤ (B+1)*(2*(B*k) + 2*(B*k)) := by
      apply Nat.mul_le_mul_left;omega
    _ < k * room B := by unfold room;nlinarith

omit [AddCommGroup W] in
lemma fits [Fintype W] {d : W → ℕ} {c : W}
    (h : 0 < d c / room (Fintype.card W)) :
    (Fintype.card W + 1) * (2*((univ.filter
      fun i : (j : W) × Fin (d j / room (Fintype.card W)) =>
          d i.1 - 1 ≤ d c - 1).card - 1) + 2*Fintype.card W) ≤ d c - 1 := by
  have dc : 1 ≤ d c := by
    obtain z|z := Nat.eq_zero_or_pos (d c)
    · simp [z] at h
    exact z
  refine le_trans (Nat.mul_le_mul_left _ (Nat.add_le_add_right
    (Nat.mul_le_mul_left _ (Nat.sub_le_sub_right ?_ _)) _)) (plenty h)
  rw [card_filter,Fintype.sum_sigma,
    show Fintype.card W * (d c / room (Fintype.card W)) =
    ∑ _ : W, d c / room (Fintype.card W) by simp]
  refine sum_le_sum fun j _ => ?_
  by_cases e : d j - 1 ≤ d c - 1
  · simpa [e] using Nat.div_le_div_right (c:=room (Fintype.card W))
      (show d j ≤ d c by omega)
  · simp [e]

def trim (n m : ℕ) := if m ≤ n then m else 0

lemma price {B m : ℕ} (hm : m ≤ B) (d : ℕ) :
    (d+1)^m ≤ (room B * (B+1)^2)^B * (d / room B).choose (trim (d / room B) m) := by
  have pos : 0 < room B := by unfold room;positivity
  let n := d / room B
  have cmp : d+1 ≤ room B * (n+1) := Nat.lt_mul_div_succ d pos
  have small : (room B * (B+1)^2)^m ≤ (room B * (B+1)^2)^B :=
    Nat.pow_le_pow_right (by positivity) hm
  refine le_trans ?_ (Nat.mul_le_mul_right _ small)
  refine le_trans (Nat.pow_le_pow_left cmp _) ?_
  change (room B * (n+1))^m ≤ _ * n.choose (trim n m)
  by_cases h : m ≤ n
  · have v : n+1 ≤ (B+1)*(n+1-m) := by
      have t : 1 ≤ n+1-m := by omega
      rw [add_mul,one_mul]
      have b := Nat.mul_le_mul_left B t
      rw [mul_one] at b; omega
    have a := Nat.pow_sub_le_descFactorial n m
    rw [Nat.descFactorial_eq_factorial_mul_choose] at a
    have fac : m.factorial ≤ (B+1)^m :=
      (Nat.factorial_le_pow m).trans (Nat.pow_le_pow_left (by omega) _)
    refine (Nat.pow_le_pow_left (Nat.mul_le_mul_left (room B) v) _).trans ?_
    rw [trim,if_pos h,mul_pow,mul_pow]
    refine (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (a.trans
      (Nat.mul_le_mul_right _ fac)))).trans_eq ?_
    rw [mul_pow (room B) ((B+1)^2),← pow_mul,mul_comm 2 m,pow_mul,sq]
    ring
  · rw [trim,if_neg h,Nat.choose_zero_right,mul_one]
    exact Nat.pow_le_pow_left (Nat.mul_le_mul_left _
      (show n+1 ≤ (B+1)^2 by nlinarith)) _

lemma fewer [Fintype W] {m : W → ℕ} (h : zeroFree id m) (n : W → ℕ) :
    zeroFree id (fun j => trim (n j) (m j)) := by
  intro a e
  exact h a (fun j => (e j).trans (by dsimp [trim];split <;> omega))

end CharacterProfile
