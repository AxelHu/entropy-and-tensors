import QuadraticTPP.Form
import Mathlib.Data.Nat.Factorization.Basic

/-! Primewise cardinal arithmetic and restriction to a Sylow group. -/
namespace QuadraticTPP
open Subgroup ClassThree
open scoped commutatorElement

def part (p n : ℕ) := p ^ n.factorization p

lemma part_mul (p : ℕ) {a b : ℕ} (ha : 0 < a) (hb : 0 < b) :
    part p (a*b) = part p a * part p b := by
  simp only [part, Nat.factorization_mul ha.ne' hb.ne', Finsupp.add_apply, pow_add]

lemma part_pow (p n k : ℕ) : part p (n^k) = part p n ^ k := by
  simp only [part, Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul, mul_comm k, pow_mul]

lemma by_part {a b : ℕ} (ha : 0 < a) (hb : 0 < b)
    (h : ∀ p : ℕ, ∀ _ : Fact p.Prime, part p a ≤ part p b) : a ∣ b := by
  apply (Nat.factorization_le_iff_dvd ha.ne' hb.ne').mp
  intro p
  by_cases hp : p.Prime
  · exact (Nat.pow_le_pow_iff_right hp.one_lt).mp (h p ⟨hp⟩)
  · simp only [Nat.factorization_eq_zero_of_not_prime _ hp, le_refl]

variable {G : Type*} [Group G] [Finite G] {p : ℕ} [Fact p.Prime]

lemma Layer.normal_sylow (s : Layer G) (P : Sylow p G) : P.toSubgroup.Normal := by
  have ng : Group.IsNilpotent G := ⟨⟨2, top_unique fun x _ =>
    second_iff.mpr (fun y => s.hi (s.lo x y))⟩⟩
  have np : ∀ q : ℕ, ∀ _ : Fact q.Prime, ∀ S : Sylow q G, S.toSubgroup.Normal :=
    ((isNilpotent_of_finite_tfae (G := G)).out 0 3).mp ng
  exact np p inferInstance P

lemma Layer.portion (s : Layer G) (P : Sylow p G) (H : Subgroup G) :
    Nat.card (H.subgroupOf P.toSubgroup) = part p (Nat.card H) := by
  haveI nP : P.toSubgroup.Normal := s.normal_sylow P
  let T : Sylow p H := Classical.choice Sylow.nonempty
  obtain ⟨Q, hQ⟩ := T.exists_comap_subtype_eq
  obtain ⟨g, e⟩ := MulAction.exists_smul_eq G P Q
  rw [Sylow.smul_eq_of_normal] at e
  subst Q
  rw [within, inf_comm, ← within]
  change Nat.card (P.toSubgroup.comap H.subtype) = _
  rw [hQ]
  exact T.card_eq_multiplicity

omit [Finite G] in
def Form.inside (t : Form G) (H : Subgroup G) : Form H where
  W := t.W.subgroupOf H
  hi := by
    intro x hx
    apply mem_center_iff.mpr
    intro y
    exact Subtype.ext ((toCenter (t.hi hx) y.val).symm.eq)
  lo x y := t.lo x.val y.val
  X := t.X.subgroupOf H
  Y := t.Y.subgroupOf H
  Z := t.Z.subgroupOf H

omit [Finite G] in
lemma Form.inheritTPP (t : Form G) (H : Subgroup G) (h : TPP t.X t.Y t.Z) :
    TPP (t.inside H).X (t.inside H).Y (t.inside H).Z := by
  intro x hx y hy z hz e
  obtain ⟨a,b,c⟩ := h x.val hx y.val hy z.val hz (congrArg Subtype.val e)
  exact ⟨Subtype.ext a, Subtype.ext b, Subtype.ext c⟩

end QuadraticTPP
