import WordSpectrum.Multiplicative
import WordSpectrum.Corners

/-! Signed products of arbitrary permutations of a nested commutator. -/
noncomputable section
namespace WordSpectrum
open BiasSpectrum Set Filter Topology
open scoped BigOperators Classical Ordinal

open scoped commutatorElement
abbrev Recipe (n : ℕ) := List (Equiv.Perm (Fin (n+1)) × ℤ)

variable {n : ℕ} {G H : Type} [Group G] [Group H]

def word : Recipe n → (Fin (n+1) → G) → G
  | [], _ => 1
  | (σ,z)::t, x => nest n (x ∘ σ) ^ z * word t x

lemma word_mem (t : Recipe n) (x : Fin (n+1) → G) :
    word t x ∈ lowerCentralSeries G n := by
  induction t with
  | nil => exact Subgroup.one_mem _
  | cons p t ih =>
    rcases p with ⟨σ,z⟩
    exact Subgroup.mul_mem _ (Subgroup.zpow_mem _ (nest_mem n _) z) ih

lemma word_map (φ : G →* H) (t : Recipe n) (x : Fin (n+1) → G) :
    φ (word t x) = word t (φ ∘ x) := by
  induction t with
  | nil => exact map_one φ
  | cons p t ih =>
    rcases p with ⟨σ,z⟩
    rw [word,word,map_mul,map_zpow,nest_map,ih]
    rfl

def rotate (σ : Equiv.Perm (Fin n)) (c : Symbol n) : Symbol n :=
  fun τ => c (σ⁻¹ * τ)

def symbol : Recipe n → Symbol (n+1)
  | [] => 0
  | (σ,z)::t => z • rotate σ (dynkin n) + symbol t

def principal (n : ℕ) : Recipe n := [(1,1)]

@[simp] lemma word_principal (x : Fin (n+1) → G) : word (principal n) x = nest n x := by
  simp [principal,word]

@[simp] lemma symbol_principal (n : ℕ) : symbol (principal n) = dynkin n := by
  funext σ;simp [principal,symbol,rotate]

theorem principal_primitive (n : ℕ) : Primitive (symbol (principal n)) := by
  rw [symbol_principal]
  exact dynkin_primitive _

end WordSpectrum
