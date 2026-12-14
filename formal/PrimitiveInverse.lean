import PrimitiveInverse.Inverse
import BiasSpectrum

/-! Consequences with the `FieldInverse` parameter discharged.
All statements below apply to arbitrary finite abelian input groups. -/
namespace PrimitiveInverse
open Set BiasSpectrum
open scoped Ordinal

theorem eberhard (k : ℕ) (hk : 2 ≤ k) :
    (∀ x ∈ closure (phases (Fin k)), ∃ r : ℚ, (r:ℝ) = x) ∧
    stage (closure (phases (Fin k))) (ω^((k-2:ℕ):Rank)) = {0} ∧
    (phases (Fin k)).WellFoundedOn (· > ·) :=
  eberhard_problem_4_3 k hk (inverse _)

variable {κ A : Type} [Fintype κ] [DecidableEq κ] [Nonempty κ]
  [AddCommGroup A] [Fintype A] {N d m : ℕ}

theorem distribution_space [NeZero N] (hk : 2 ≤ Fintype.card κ)
    (ann : ∀ a : A, N • a = 0) :
    laws κ A = range (Model.center (κ:=κ) (A:=A) (N:=N)) :=
  laws_iff_center (inverse _) hk ann

theorem stabilizers (hk : Fintype.card κ = d+2) (j : ℕ) :
    stage (laws κ A) (ω^(d:Rank)*j) =
      {μ ∈ laws κ A | j ≤ primeLength (Nat.card (stabilizer μ))} :=
  stabilizer_formula (inverse _) hk j

theorem last_law (hk : Fintype.card κ = d+2) :
    stage (laws κ A) (ω^(d:Rank)*(primeLength (Nat.card A) : Rank)) = {independent} :=
  laws_last (inverse _) hk

theorem last_moment (hk : Fintype.card κ = d+2) (hm : 0 < m) :
    stage (closure (moment m '' genuine κ A)) (ω^(d:Rank)*(primeLength (Nat.card A) : Rank)) =
      {(Fintype.card A:ℝ)⁻¹} :=
  moment_last (inverse _) hk hm

#print axioms eberhard
#print axioms distribution_space
#print axioms stabilizers
#print axioms last_law
#print axioms last_moment
end PrimitiveInverse
