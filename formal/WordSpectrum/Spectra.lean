import WordSpectrum.Measured
import WordSpectrum.Realization
import WordSpectrum.Unbounded

/-! Sharp ordinal rank of identity probabilities for actual finite groups of bounded class. -/
noncomputable section
namespace WordSpectrum
open BiasSpectrum Set Filter Topology
open scoped BigOperators Classical Ordinal

open scoped commutatorElement
variable {d n m : ℕ} {A : Type} [AddCommGroup A]

lemma embed_packets (r : Recipe n) (m : ℕ) : pool (symbol r) m ⊆ groupSpectrum r m := by
  rintro _ ⟨A,μ,hμ,rfl⟩
  obtain ⟨G,_,_,φ,h,hs,rfl⟩ := realization r hμ
  exact quotient_probability r hs h m

lemma genuine_powers {μ : Law A} (h : μ ∈ genuine (Fin (d+2)) A) (hm : 0 < m) :
    μ^m ∈ genuine (Fin (d+2)) A := by
  induction m with
  | zero => contradiction
  | succ m ih =>
    by_cases h₀ : m = 0
    · simpa [h₀] using h
    rw [pow_succ]
    exact genuine_mul (ih (Nat.pos_of_ne_zero h₀)) h

theorem group_ceiling (r : Recipe (d+1)) (hm : 0 < m) :
    groupSpectrum r m ⊆ phases (Fin (d+3)) := by
  rintro _ ⟨G,_,_,h,rfl⟩
  obtain ⟨A,φ,hs,he⟩ := faithful_sensor h
  rw [←identity_probability r hs h m he,fold_moment]
  exact zero_in_phases (genuine_powers ((hs.separate h r).genuine) hm)

theorem group_rank (r : Recipe (d+1)) (hr : Primitive (symbol r)) (hm : 0 < m) :
    exactRank (d+1) (groupSpectrum r m) := by
  apply ceiling (group_ceiling r hm)
  apply stage_mono (closure_mono (embed_packets r m)) _
  rw [(pool_rank hr hm).2.1]
  exact mem_singleton _

theorem commutator_rank (d : ℕ) (hm : 0 < m) :
    exactRank (d+1) (groupSpectrum (principal (d+1)) m) :=
  group_rank _ (principal_primitive _) hm

end WordSpectrum
