import PolynomialSpectrum.Significant
import PolynomialSpectrum.Smoothing

/-! Within a fixed stabilizer stratum, laws are finite images one degree down. -/
noncomputable section
namespace PolynomialSpectrum
open BiasSpectrum Set Filter Topology
open scoped BigOperators Classical Ordinal


variable {d : ℕ} {A : Type} [AddCommGroup A] [Fintype A] {μ ν : Law A}

def height (μ : Law A) := primeLength (Nat.card (stabilizer μ))

lemma height_le (μ : Law A) : height μ ≤ primeLength (Nat.card A) :=
  length_mono ⟨_,(stabilizer μ).card_mul_index.symm⟩ Nat.card_pos

lemma same_stab (h : stabilizer ν ≤ stabilizer μ) (hh : height μ ≤ height ν) :
    stabilizer ν = stabilizer μ := by
  apply AddSubgroup.eq_of_le_of_card_ge h
  exact le_of_not_gt fun ht => (length_strict (AddSubgroup.card_dvd_of_le h) ht).not_ge hh

theorem chart_at (d : ℕ) (μ : Law A) {N : ℕ} [NeZero N] (ann : ∀ a : A, N • a = 0) :
    ∃ (B : Alphabet) (O : Set (Law A)), (∀ b : B.obj, N • b = 0) ∧ IsOpen O ∧ μ ∈ O ∧
      ∀ ν ∈ cloud (d+2) A, ν ∈ O → height μ ≤ height ν →
        ν ∈ reads (d+1) A B.obj := by
  obtain ⟨δ,hδ,hm⟩ := zone_self μ
  obtain ⟨k,hk⟩ := significant μ hδ ann (d+1)
  let H := stabilizer μ
  let B : Alphabet := {obj:=Code μ k N × H}
  have h₀ : MapsTo (smooth H) (zone μ δ ∩ exactLaws (d+2) A) (reads (d+1) A B.obj) := by
    rintro _ ⟨h,⟨X,P,hp,rfl⟩⟩
    obtain ⟨Q,hq,he⟩ := hk X.obj P hp h
    exact read_mod H (P:=P) hq he
  have h₁ := h₀.closure (smooth_continuous H)
  rw [(reads_closed _ _ _).closure_eq] at h₁
  refine ⟨B,zone μ δ,?_,zone_open _ _,hm,?_⟩
  · intro b
    change N • (b : Code μ k N × H) = 0
    exact Prod.ext (ZModModule.char_nsmul_eq_zero N b.1) (Subtype.ext (ann b.2.val))
  intro ν hn hz hh
  have hs : H ≤ stabilizer ν := (same_stab (zone_stab hδ hz) hh).symm.le
  have h₂ := h₁ ((zone_open μ δ).inter_closure (show ν ∈ zone μ δ ∩
    closure (exactLaws (d+2) A) from ⟨hz,hn⟩))
  rwa [smooth_eq H hs] at h₂

theorem drop_degree {μ : Law A} {N : ℕ} [NeZero N] (ann : ∀ a : A, N • a = 0)
    (hm : μ ∈ cloud (d+2) A) :
    ∃ (B : Alphabet) (θ : B.obj → A) (ν : Law B.obj),
      (∀ b : B.obj, N • b = 0) ∧ ν ∈ cloud (d+1) B.obj ∧ transport θ ν = μ := by
  obtain ⟨B,O,hB,_,ho,h⟩ := chart_at d μ ann
  obtain ⟨θ,ν,hν,he⟩ := mem_iUnion.mp (h μ hm ho le_rfl)
  exact ⟨B,θ,ν,hB,hν,he⟩

end PolynomialSpectrum
