import Mathlib.Analysis.Fourier.FiniteAbelian.PontryaginDuality
import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots
import Mathlib.Tactic.Ring
/-! Recovering subgroup detection from cyclic character orders. -/
noncomputable section
namespace SpectralFlags
open Finset
open scoped Classical
variable {C : Type*} [AddCommGroup C] (χ : AddChar C ℂ) {p n : ℕ}

def killed (v : C) : ℤ := if χ v = 1 then 1 else 0

/-- Logarithm to base p of the order, truncated at n. -/
def level (p n : ℕ) (v : C) : ℤ :=
  ∑ i ∈ range n, (1 - killed χ (p^i • v))

lemma step (ann : ∀ x : C, p^n • x = 0) (v : C) :
    level χ p n v - level χ p n (p • v) = 1 - killed χ v := by
  have h := sum_range_sub' (fun i => (1 : ℤ) - killed χ (p^i • v)) n
  rw [sum_sub_distrib] at h
  simpa only [pow_succ, mul_smul, ann, show killed χ 0 = 1 by
    simp [killed,χ.map_zero_eq_one], sub_self,sub_zero,pow_zero,one_smul,level] using h

lemma primitive (hp : Nat.Prime p) (ann : ∀ x : C, p^n • x = 0)
    (x : C) (nz : χ x ≠ 1) : ∃ u : C, IsPrimitiveRoot (χ u) p := by
  suffices aux : ∀ k : ℕ, ∀ v : C, p^k • v = 0 → χ v ≠ 1 →
      ∃ u : C, IsPrimitiveRoot (χ u) p from aux n x (ann x) nz
  intro k
  induction k with
  | zero =>
    intro v h ne
    simp only [pow_zero,one_smul] at h
    exact (ne (h.symm ▸ χ.map_zero_eq_one)).elim
  | succ k ih =>
    intro v h ne
    rw [pow_succ,mul_smul] at h
    by_cases q : χ (p • v) = 1
    · rw [χ.map_nsmul_eq_pow] at q
      have eq := ((Nat.dvd_prime hp).mp (orderOf_dvd_of_pow_eq_one q)).resolve_left
        (fun e => ne (orderOf_eq_one_iff.mp e))
      exact ⟨v,q,fun l hl => eq ▸ orderOf_dvd_of_pow_eq_one hl⟩
    · exact ih _ h q

lemma orbit [Finite C] (hp : Nat.Prime p) {u : C} (hu : IsPrimitiveRoot (χ u) p) (x : C) :
    ∑ i ∈ range p, killed χ (x + i • u) = killed χ (p • x) := by
  haveI : NeZero p := ⟨hp.ne_zero⟩
  have inv : ∀ i : ℕ, χ (x + i • u) = 1 ↔ χ u ^ i = (χ x)⁻¹ := by
    intro i
    have nz : χ x ≠ 0 := by
      intro e;have h := χ.norm_apply x;rw [e,norm_zero] at h;exact zero_ne_one h
    rw [χ.map_add_eq_mul,χ.map_nsmul_eq_pow, mul_eq_one_iff_inv_eq₀ nz,eq_comm]
  by_cases h : χ (p • x) = 1
  · obtain ⟨j,hj,eq⟩ := hu.eq_pow_of_pow_eq_one (ξ:=(χ x)⁻¹)
      (by rw [inv_pow,← χ.map_nsmul_eq_pow,h,inv_one])
    rw [show killed χ (p • x) = 1 by simp [killed,h]]
    refine Eq.trans ?_ (show (∑ i ∈ range p, if i = j then (1:ℤ) else 0) = 1
      by simp [hj])
    refine sum_congr rfl fun i hi => ?_
    simp only [killed,inv,← eq,show χ u ^ i = χ u ^ j ↔ i=j from
      ⟨hu.pow_inj (mem_range.mp hi) hj,fun e => by rw [e]⟩]
  · rw [show killed χ (p • x) = 0 by simp [killed,h]]
    refine sum_eq_zero fun i _ => ?_
    have neq : χ (x+i • u) ≠ 1 := by
      intro e
      apply h
      have a := congrArg (· ^ p) e
      dsimp at a
      rw [χ.map_add_eq_mul,χ.map_nsmul_eq_pow,mul_pow,← pow_mul,
        Nat.mul_comm i, pow_mul,hu.pow_eq_one,one_pow,mul_one,one_pow] at a
      rwa [χ.map_nsmul_eq_pow]
    simp [killed,neq]

theorem average [Fintype C] (hp : Nat.Prime p) (ann : ∀ x : C, p^n • x = 0) :
    (∑ v : C, ((p:ℤ) * level χ p n v - (p+1:ℤ) * level χ p n (p • v)
      + level χ p n (p • (p • v)))) =
    if ∃ x : C, χ x ≠ 1 then ((p:ℤ)-1) * Fintype.card C else 0 := by
  by_cases ne : ∃ x : C, χ x ≠ 1
  · obtain ⟨x,hx⟩ := ne
    obtain ⟨u,hu⟩ := primitive χ hp ann x hx
    have e : ∑ v : C, killed χ (p • v) = p * ∑ v : C, killed χ v := by
      simp_rw [← orbit χ hp hu]
      rw [sum_comm]
      have t (i : ℕ) : ∑ v : C, killed χ (v + i • u) = ∑ v : C, killed χ v :=
        Equiv.sum_comp (Equiv.addRight (i • u)) (killed χ)
      simp [t]
    rw [if_pos ⟨x,hx⟩]
    have f (v : C) : (p:ℤ) * level χ p n v - (p+1:ℤ) * level χ p n (p • v)
        + level χ p n (p • (p • v)) = ((p:ℤ)-1) - p * killed χ v +
          killed χ (p • v) := by
      calc
        _ = (p:ℤ) * (level χ p n v - level χ p n (p • v)) -
          (level χ p n (p • v) - level χ p n (p • (p • v))) := by ring
        _ = _ := by rw [step χ ann,step χ ann];ring
    simp_rw [f]
    rw [sum_add_distrib,sum_sub_distrib,← mul_sum,e,sub_add_cancel,sum_const,
      nsmul_eq_mul,card_univ,mul_comm]
  · push Not at ne
    simp [ne,level,killed]

end SpectralFlags
