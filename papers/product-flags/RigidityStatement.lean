import ProductFlags

open Finset Real
open scoped Pointwise

namespace ProductFlags.RigidityStatement

open ProductFlags.Asymptotic

/-- The exact logarithmic lower envelope and its finite equality case. -/
theorem logEnvelope {d : ℕ→ℕ} (h : Schedule d) {N : ℕ} (hn : 1≤N) :
    log (N:ℝ)/log 2≤ integrated d N ∧
      (integrated d N=log (N:ℝ)/log 2 →
        ∃ k : ℕ, N=2^k ∧ ∀ j∈Ico 1 N,d j=block j) :=
  Rigidity.schedule_rigidity h hn

/-- After normalization, the two extremizing product factors are one subgroup. -/
theorem groupStep {G : Type*} [Group G] [DecidableEq G]
    (A B : Finset G) (a1 : 1∈A) (b1 : 1∈B) (ab : A.card=B.card)
    (h : (A*B).card=A.card) :
    ∃ H : Subgroup G, (A : Set G)=(H:Set G) ∧ (B:Set G)=(H:Set G) :=
  Rigidity.normalized_product_subgroup A B a1 b1 ab h

end ProductFlags.RigidityStatement
