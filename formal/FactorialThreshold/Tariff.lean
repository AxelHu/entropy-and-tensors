import FactorialThreshold.Reserve

noncomputable section
namespace FactorialThreshold
open Finset Function Module ExteriorSieve
open scoped Classical

variable {K V W : Type} [Field K] [AddCommGroup V] [Module K V]
  [AddCommGroup W] [Module K W] {h : ℕ}

variable [FiniteDimensional K V] {r : ℕ}
  {s t : Finset (Submodule K V)} {A B H S : Submodule K V}

variable {u b : ℕ}

lemma tariff (hS : cod S = u) (hr : uniform s r) (hc : ∀ H ∈ s, H ⊔ S = ⊤)
    (hA : A ≤ S) (hR : cod A = r) (hh : 0 < h) (hb : b ≤ u)
    (hv : volume (reduced S s) (h+1)+b*(r-u).choose h ≤ volume s (h+1)) :
    pressure (reduced S s) r (h+1) + h*b*(r-u).choose (h+1) ≤
    pressure (insert A s) r (h+1) + r*((h+1)*u).choose (h+1) := by
  let t := insert A s
  let z := reduced S s
  let d := meetRank S A s
  let C := r.choose (h+1)
  let C' := (r-u).choose (h+1)
  let R := r*((h+1)*u).choose (h+1)
  have ht : uniform t r := by
    intro U hU
    rcases mem_insert.mp hU with rfl|hU
    · exact hR
    exact hr U hU
  have h1 := pressure_eq ht h
  have h2 := pressure_eq (uniform_cut hr hc) h
  have h3 : (width t + d) * C = (width z + r)*C :=
    congrArg (· * C) (meet_width hA hR s)
  change _ + _ * C = _ at h1
  change pressure z r (h+1) + width z * C = r * volume z (h+1) at h2
  change pressure z r (h+1) + h*b*C' ≤ pressure t r (h+1) + R
  by_cases hd : h*u ≤ d
  · have hu : d+u ≤ r := by
      have a : d ≤ cod (cut S A) := cod_antitone le_sup_left
      have e : cod (cut S A) + cod S = cod A := cod_restrict hA
      omega
    have h4 : r*(volume z (h+1)+C) ≤ r*(volume t (h+1)+d.choose (h+1)) :=
      Nat.mul_le_mul_left _ (meet_price hc hR h)
    have h5 : r*d.choose (h+1) + h*u*C' ≤ d*C := block_floor hd hu hh
    nlinarith only [h1,h2,h3,h4,h5,Nat.zero_le R,Nat.mul_le_mul_right C' (Nat.mul_le_mul_left h hb)]
  have h4 : volume s (h+1) + C ≤ volume t (h+1) + ((h+1)*u).choose (h+1) := by
    have a : cod (A ⊔ common s) ≤ (h+1)*u := by
      rw [Nat.succ_mul]
      have a : cod (A ⊔ common s) ≤ d + cod S := meet_original S A s
      omega
    have z := price s A h
    rw [hR] at z
    exact z.trans (Nat.add_le_add_left (Nat.choose_le_choose _ a) _)
  have h5 : r*(volume z (h+1) + b*(r-u).choose h) ≤ r*volume s (h+1) :=
    Nat.mul_le_mul_left r hv
  have h6 : b*(h*C') ≤ b*(r*(r-u).choose h) := Nat.mul_le_mul_left b (choose_unit r u h)
  unfold R
  nlinarith only [h1,h2,h3,Nat.mul_le_mul_left r h4,h5,h6,Nat.zero_le (d*C)]


end FactorialThreshold
end
