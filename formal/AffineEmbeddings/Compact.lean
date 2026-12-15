import AffineEmbeddings.Model

/-! Compactness of the normalized states, including their linear parts. -/

noncomputable section
namespace AffineEmbeddings
open Finset
open scoped Classical

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
variable {A : Type*}

namespace Model
variable (m : Model E F A)

def lawSet : Set (ℝ × Emb E F) := {p | m.Legal p.1 p.2}

lemma closed_lawSet : IsClosed m.lawSet := by
  have he : m.lawSet = {p : ℝ × Emb E F |
    m.r ≤ p.1 ∧ p.1 ≤ m.r / m.b ∧ m.Fits p.2 ∧ Upper p.1 p.2 ∧ m.κ*p.1 ≤ sizeOn m.X p.2} :=
    Set.ext (fun p => ⟨fun (h : m.Legal p.1 p.2) => ⟨h.low,h.high,h.fits,h.upper,h.lower⟩,
      fun ⟨a,b,c,d,e⟩ => ⟨a,b,c,d,e⟩⟩)
  rw [he]
  simp only [Fits,Upper,Set.setOf_and,Set.setOf_forall]
  refine (isClosed_le continuous_const continuous_fst).inter
    ((isClosed_le continuous_fst continuous_const).inter ?_)
  refine IsClosed.inter (isClosed_iInter (fun x => isClosed_iInter (fun _ => ?_))) ?_
  · exact m.dst.cp.isClosed.preimage ((continuous_ev x).comp continuous_snd)
  exact (isClosed_iInter (fun _ => isClosed_le (by fun_prop) (by fun_prop))).inter
    (isClosed_le (by fun_prop) (by fun_prop))

variable [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]

lemma compact_lawSet : IsCompact m.lawSet := by
  obtain ⟨B,_,hB⟩ := m.dst.cp.isBounded.exists_pos_norm_le
  apply (isCompact_Icc (a := m.r) (b := m.r/m.b) |>.prod
    ((isCompact_closedBall (0 : E →L[ℝ] F) (m.r/m.b)).prod
      (isCompact_closedBall (0:F) (B + m.r/m.b * ‖m.z‖)))).of_isClosed_subset
    m.closed_lawSet
  rintro ⟨ρ,f⟩ (h : m.Legal ρ f)
  refine ⟨⟨h.low,h.high⟩,?_,?_⟩
  · rw [Metric.mem_closedBall,dist_zero_right]
    exact (f.1.opNorm_le_bound h.pos.le h.upper).trans h.high
  · rw [Metric.mem_closedBall,dist_zero_right]
    change ‖f.2‖ ≤ _
    apply (norm_le_norm_add_norm_sub (ev f m.z) f.2).trans
    apply add_le_add (hB _ (h.fits _ m.hz))
    rw [ev,add_sub_cancel_left]
    exact (h.upper _).trans (mul_le_mul_of_nonneg_right h.high (norm_nonneg _))

lemma compact_admissible : IsCompact m.admissible := by
  have he : m.admissible = Prod.snd '' m.lawSet := by
    ext f
    exact ⟨fun ⟨ρ,h⟩ => ⟨(ρ,f),h,rfl⟩,by rintro ⟨⟨ρ,g⟩,h,rfl⟩; exact ⟨ρ,h⟩⟩
  rw [he]
  exact m.compact_lawSet.image continuous_snd

end Model

end AffineEmbeddings
