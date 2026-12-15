import ExteriorSieve.Sieve
import Mathlib.SetTheory.Cardinal.Finite

noncomputable section
namespace ExteriorSieve
open Finset Function
open scoped Classical

variable {ι : Type} [Fintype ι] {s t : Finset ι} {f : Finset ι → ℝ}
  {i : ι} {a b : ℝ} {G F : Finset ι → Prop}

def iid (ι : Type) [Fintype ι] (a : ℝ) (t : Finset ι) :=
  a^t.card * (1-a)^(univ \ t).card

lemma iid_nonneg (ha : 0 ≤ a) (hb : a ≤ 1) (t : Finset ι) : 0 ≤ iid ι a t :=
  mul_nonneg (pow_nonneg ha _) (pow_nonneg (sub_nonneg.mpr hb) _)

lemma iid_hit (a : ℝ) (s : Finset ι) : hit (iid ι a) s = a^s.card := by
  let g (i : ι) := if i ∉ s then 1-a else 0
  have e : ∏ i, (a + g i) = a^s.card := by
    have z : (fun i => a + g i) = fun i => if i ∈ s then a else 1 := by
      ext i
      by_cases hi : i ∈ s <;> simp [hi,g]
    rw [show (∏ i, (a + g i)) = ∏ i, (if i ∈ s then a else 1) from
      congrArg (Finset.prod univ) z, ←prod_filter]
    simp
  rw [←e, prod_add (fun _ => a) g, powerset_univ]
  apply sum_congr rfl
  intro t _
  have zg : (∏ i ∈ univ \ t, g i) =
      if s ⊆ t then (1-a)^(univ \ t).card else 0 := by
    have p : (∀ i ∈ univ \ t, i ∉ s) ↔ s ⊆ t := by
      exact ⟨fun h i hi => by_contra fun hn => h i (mem_sdiff.mpr ⟨mem_univ _, hn⟩) hi,
        fun h i hi z => (mem_sdiff.mp hi).2 (h z)⟩
    unfold g
    simp only [prod_ite_zero,p,prod_const]
  simp [zg,iid,mul_ite]

def uniformLaw {Ω : Type} (z : Ω → Finset ι) (t : Finset ι) :=
  (Nat.card {x // z x = t} : ℝ) / Nat.card Ω

lemma uniform_hit {Ω : Type} [Finite Ω] (z : Ω → Finset ι) (t : Finset ι) :
    hit (uniformLaw z) t = (Nat.card {x // t ⊆ z x} : ℝ) / Nat.card Ω := by
  letI := Fintype.ofFinite Ω
  have c (p : Ω → Prop) [DecidablePred p] :
      (Nat.card {x // p x} : ℝ) = ∑ x, if p x then (1:ℝ) else 0 := by
    rw [sum_boole,Nat.card_eq_fintype_card,Fintype.card_subtype]
  unfold hit uniformLaw
  have e (P : Prop) [Decidable P] (b : Ω → ℝ) :
      (if P then (∑ i, b i) / Nat.card Ω else 0) =
        (∑ i, if P then b i else 0) / Nat.card Ω := by
    by_cases h : P <;> simp [h]
  simp_rw [c,e]
  simp_rw [div_eq_mul_inv]
  rw [←sum_mul, sum_comm]
  congr 1
  apply sum_congr rfl
  intro x _
  by_cases hx : t ⊆ z x
  · rw [if_pos hx,sum_eq_single (z x)]
    · simp [hx]
    · intro y _ hy; simp [Ne.symm hy]
    · simp
  · rw [if_neg hx]
    apply sum_eq_zero
    intro y _
    by_cases hy : z x = y
    · subst y; simp [hx]
    · simp [hy]

end ExteriorSieve
end
