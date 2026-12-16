import Pruning.Lottery

/-! Exhibit a finite sample space with ordinary real probabilities. -/
open Finset
namespace Pruning
set_option maxHeartbeats 1200000

theorem Mix.flatten {A : Type} {L : Mix A} {P : A → Prop} (h : L.all P) :
    ∃ (Ω : Type) (_ : Fintype Ω) (p : Ω → ℝ) (v : Ω → A),
      (∀ i, 0 ≤ p i) ∧ ∑ i, p i = 1 ∧ (∀ i, P (v i)) ∧
        ∀ f : A → ℝ, L.avg f = ∑ i, p i * f (v i) := by
  induction L with
  | sure x =>
    refine ⟨Unit,inferInstance,fun _ => 1,fun _ => x,fun _ => zero_le_one,?_,fun _ => h,?_⟩
    · simp
    · simp [avg]
  | flip t ht ht' L R ll rr =>
    obtain ⟨Ω,iΩ,p,v,hp,sp,ep,ap⟩ := ll h.1
    obtain ⟨Λ,iΛ,q,u,hq,sq,eq,aq⟩ := rr h.2
    let w : Ω ⊕ Λ → ℝ := Sum.elim (fun i => t * p i) (fun i => (1-t) * q i)
    let z : Ω ⊕ Λ → A := Sum.elim v u
    refine ⟨Ω ⊕ Λ,inferInstance,w,z,?_,?_,?_,?_⟩
    · rintro (i|i)
      · exact mul_nonneg ht (hp i)
      · exact mul_nonneg (sub_nonneg.mpr ht') (hq i)
    · simp only [Fintype.sum_sum_type,w,Sum.elim_inl,Sum.elim_inr,← mul_sum,sp,sq]
      ring
    · rintro (i|i)
      · exact ep i
      · exact eq i
    · intro f
      rw [avg,ap,aq,Fintype.sum_sum_type]
      simp only [w,z,Sum.elim_inl,Sum.elim_inr,mul_assoc,← mul_sum]

end Pruning
