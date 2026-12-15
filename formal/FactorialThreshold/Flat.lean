import FactorialThreshold.Compression
import ExteriorSieve.Interval
import Mathlib.LinearAlgebra.Dual.Lemmas
import FactorialThreshold.Gap
import Mathlib.Tactic.Linarith

noncomputable section
namespace FactorialThreshold
open Finset Function Module ExteriorSieve
open scoped Classical

variable {K V W : Type} [Field K] [AddCommGroup V] [Module K V]
  [AddCommGroup W] [Module K W] {h : ℕ}

variable [FiniteDimensional K V] {r : ℕ}
  {s t : Finset (Submodule K V)} {A B H S : Submodule K V}

/-- Work dually: a site is specified by the kernel of the corresponding
quotient, as in ExteriorSieve. -/
def common (s : Finset (Submodule K V)) := ⨅ H ∈ s, H
def bands (s : Finset (Submodule K V)) (k : ℕ) :=
  ⨆ H ∈ s, strip H k
def width (s : Finset (Submodule K V)) := cod (common s)
def volume (s : Finset (Submodule K V)) (k : ℕ) := finrank K (bands s k)
def uniform (s : Finset (Submodule K V)) (r : ℕ) := ∀ H ∈ s, cod H = r

lemma cod_add (A : Submodule K V) : cod A + finrank K A = finrank K V :=
  A.finrank_quotient_add_finrank

lemma cod_antitone (h : A ≤ B) : cod B ≤ cod A := by
  have := cod_add A
  have := cod_add B
  have := Submodule.finrank_mono h
  omega

lemma cod_eq (h : A ≤ B) (e : cod A = cod B) : A = B :=
  Submodule.eq_of_le_of_finrank_eq h (by have := cod_add A;have := cod_add B;omega)

lemma cod_lattice (A B : Submodule K V) :
    cod (A ⊓ B) + cod (A ⊔ B) = cod A + cod B := by
  have := cod_add (A ⊓ B)
  have := cod_add (A ⊔ B)
  have := cod_add A
  have := cod_add B
  have := A.finrank_sup_add_finrank_inf_eq B
  omega

omit [FiniteDimensional K V] in
lemma common_insert (s : Finset (Submodule K V)) (H : Submodule K V) :
    common (insert H s) = H ⊓ common s := Finset.iInf_insert H s id

omit [FiniteDimensional K V] in
lemma common_le (hH : H ∈ s) : common s ≤ H :=
  iInf_le_of_le H (iInf_le_of_le hH le_rfl)

omit [FiniteDimensional K V] in
lemma below (h : A ≤ H) (k : ℕ) : strip H (k+1) ≤ strip A (k+1) := narrower h

omit [FiniteDimensional K V] in
lemma bands_le (s : Finset (Submodule K V)) (h : ℕ) :
    bands s (h+1) ≤ strip (common s) (h+1) :=
  iSup_le fun _ => iSup_le fun hH => narrower (common_le hH)

omit [FiniteDimensional K V] in
lemma strip_cap (A B : Submodule K V) (h : ℕ) :
    strip A (h+1) ⊓ strip B (h+1) = strip (A ⊔ B) (h+1) := by
  ext f
  simp only [Submodule.mem_inf, in_strip, sup_le_iff]

lemma price (s : Finset (Submodule K V)) (H : Submodule K V) (h : ℕ) :
    volume s (h+1) + (cod H).choose (h+1) ≤
      volume (insert H s) (h+1) + (cod (H ⊔ common s)).choose (h+1) := by
  have h1 := (strip H (h+1)).finrank_sup_add_finrank_inf_eq (bands s (h+1))
  have h2 := Submodule.finrank_mono
    (inf_le_inf_left (strip H (h+1)) (bands_le s h))
  rw [strip_cap, rank_strip] at h2
  rw [rank_strip] at h1
  have h3 : bands (insert H s) (h+1) = strip H (h+1) ⊔ bands s (h+1) :=
    Finset.iSup_insert H s _
  unfold volume
  rw [h3]
  omega


end FactorialThreshold
end
