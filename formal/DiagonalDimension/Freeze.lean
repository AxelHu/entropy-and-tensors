import DiagonalDimension.Bundle

/-! Pass to a deterministic schedule with the same probability lower bound. -/
noncomputable section
namespace DiagonalDimension
open Finset
open scoped Classical
open PadicOverlap PadicOverlap.Law
open DiagonalOverlap

variable {A I J : Type*} [Fintype A] [Fintype I] [Fintype J] {t : ℕ}


lemma heavy_packet {Ω R Γ : Type*} [Fintype Ω] [Fintype Γ]
    (μ : Law Ω) (ν : Law Γ) (T : Ω → Finset R) (v : Ω × Γ → R → ℝ)
    (hv : ∀ x i, 0 ≤ v x i) :
    ∃ s, (indep μ ν).mass (success v (fun x => T x.1)) ≤
      ν.mass (univ.filter fun x => 1 ≤ ∑ i : T s, v (s,x) i.val) := by
  obtain ⟨s,hs⟩ := heavy_slice μ ν (success v (fun x => T x.1))
  refine ⟨s,hs.trans (m_mono _ ?_)⟩
  intro x hx
  have he : packet (v (s,x)) (T s) ⊆ T s ∧ qualifies (v (s,x)) (packet (v (s,x)) (T s)) :=
    (mem_filter.mp (mem_filter.mp hx).2).2
  exact mem_filter.mpr ⟨mem_univ _,success_total _ _ (hv (s,x)) he⟩

namespace DIFS
variable (D : DIFS A I) (S : Finset I) (ε : ℝ) (B : Bundle t J)

theorem freeze {k : ℕ} {m n a : Fin k → ℕ} [∀ i, NeZero (n i)] (ho : ordered m n a)
    (ht : ∀ i, ends (a i) (m i) (n i) ≤ t)
    (v : Trial m n (Fin t) A → Item m n → ℝ)
    (hv : ∀ x j, v x j = ε^2 * D.billAt S ε (a j.1) j.2 x.2) :
    ∃ (J : Type) (_ : Fintype J) (B : Bundle t J),
      (trials m n (fun _ : Fin t => D.μ)).mass
        (success v (fun x => DiagonalOverlap.tests m n x.1)) ≤ (D.law t).mass (D.heavy S ε B) := by

  have hv' (x : Trial m n (Fin t) A) (i : Item m n) : 0 ≤ v x i := by
    rw [hv]
    exact mul_nonneg (sq_nonneg ε) (D.score_nn _ _ _ _)
  obtain ⟨s,hs⟩ := heavy_packet (joint (α:=fun i => Choice (m i) (n i))
    fun i => pickLaw (m i) (n i)) (D.law t) (DiagonalOverlap.tests m n) v hv'
  refine ⟨↥(DiagonalOverlap.tests m n s),inferInstance,collection ho ht s,?_⟩
  refine le_trans hs (m_mono (D.law t) ?_)
  intro x hx
  refine mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hx).2.trans_eq ?_⟩
  exact sum_congr rfl fun i _ => hv (s,x) i.val

end DIFS

end DiagonalDimension
