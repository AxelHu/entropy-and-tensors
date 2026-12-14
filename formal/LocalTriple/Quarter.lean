import LocalTriple.Classification
import Mathlib.GroupTheory.IndexNormal
import Mathlib.Tactic.Group

/-! # Small order forced by two incomparable cyclic subgroups -/
namespace LocalTriple
open Subgroup ClassThree
variable {K : Type*} [Group K] [Finite K]

lemma uncommon (nc : ¬ IsCyclic K) :
    ∃ x y : K, x ∉ zpowers y ∧ y ∉ zpowers x := by
  obtain ⟨x,hmax⟩ := Finite.exists_max (fun t : K => Nat.card (zpowers t))
  have nx : zpowers x ≠ ⊤ := fun e => nc (isCyclic_iff_exists_zpowers_eq_top.mpr ⟨x,e⟩)
  obtain ⟨y,_,ny⟩ := Set.not_subset.mp (show ¬ ((⊤:Subgroup K):Set K) ⊆ zpowers x from
    fun l => nx (top_unique l))
  refine ⟨x,y,fun h => ny ?_,ny⟩
  rw [eq_of_le_of_card_ge (zpowers_le_of_mem h) (hmax y)]
  exact mem_zpowers _

lemma half_square {x y : K} (hx : (zpowers x).index = 2) (hy : (zpowers y).index = 2)
    (n : y ∉ zpowers x) : ∃ t ∈ zpowers y, t^2 = x^2 := by
  have m := mem_powers_iff_mem_zpowers.mpr (sq_mem_of_index_two hy x)
  obtain ⟨k,e⟩ := (Submonoid.mem_powers_iff _ _).mp m
  rcases Nat.even_or_odd k with ⟨d,rfl⟩|⟨d,rfl⟩
  · exact ⟨y^d,npow_mem_zpowers _ _,by rwa [pow_two,←pow_add]⟩
  · have h : y^(2*d+1) ∈ zpowers x := e.symm ▸ sq_mem_of_index_two hx x
    rw [pow_succ,pow_mul] at h
    exact (n ((zpowers x).mul_mem_cancel_left
      ((zpowers x).pow_mem (sq_mem_of_index_two hx y) d) |>.mp h)).elim

omit [Finite K] in
lemma fourth {x t : K} (hx : (zpowers x).index = 2) (eq : t^2 = x^2) :
    (t * x⁻¹)^4 = 1 := by
  let c := t*x*t⁻¹
  have mc : c ∈ zpowers x := (normal_of_index_eq_two hx).conj_mem x (mem_zpowers _) t
  have cc : Commute c x := by
    obtain ⟨k,h⟩ := mem_zpowers_iff.mp mc
    exact h ▸ (Commute.refl x).zpow_left k
  have ce : c^2 = x^2 := by
    calc
      _ = t * x^2 * t⁻¹ := by unfold c;simp only [pow_two];group
      _ = _ := by rw [←eq];group
  have z : (t * x⁻¹)^2 = c⁻¹*x := by
    calc
      _ = c⁻¹*t^2*x⁻¹ := by unfold c;simp only [pow_two];group
      _ = _ := by rw [eq];group
  rw [show 4 = 2*2 from rfl,pow_mul,z,cc.inv_left.mul_pow,inv_pow,ce,inv_mul_cancel]

lemma small_outsider {J : Subgroup K} (idx : J.index = 2) (h : Blocked K)
    {z : K} (nz : z ∉ J) (e : z^4 = 1) : Nat.card K ≤ 8 := by
  have card : Nat.card (zpowers z) ≤ 4 := by
    rw [Nat.card_zpowers]
    exact Nat.le_of_dvd (by decide) (orderOf_dvd_of_pow_eq_one e)
  rcases h with h|h
  · omega
  rcases h J (zpowers z) with l|l|⟨_,i⟩
  · have m := mono l
    have eq := J.index_mul_card
    rw [idx] at eq
    omega
  · exact (nz (l (mem_zpowers _))).elim
  have eq := (zpowers z).index_mul_card
  rw [i] at eq
  omega

end LocalTriple
