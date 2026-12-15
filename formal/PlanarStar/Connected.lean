import PlanarStar.Continuous

open Metric Set
noncomputable section
namespace PlanarStar

variable {T : Type*} [TopologicalSpace T] {S : T → Scene}
set_option maxHeartbeats 750000

lemma Moving.open_strong (h : Moving S) (hs : ∀ t,(S t).Symmetric) : IsOpen {t | (S t).Strong} := by
  let U := sphere (0:State) 1
  letI : CompactSpace (↥U) := isCompact_iff_compactSpace.mp (isCompact_sphere _ _)
  let E := {p : T × U | (S p.1).form p.2.val p.2.val ≤ 0}
  have he : IsClosed E := isClosed_le
    ((h.comp continuous_fst).form (continuous_subtype_val.comp continuous_snd)) continuous_const
  have he' := isClosedMap_fst_of_compactSpace E he
  have heq : {t | (S t).Strong}ᶜ = Prod.fst '' E := by
    ext t
    constructor
    · intro hn
      change ¬ (∀ y, y ≠ 0 → 0 < (S t).form y y) at hn
      push Not at hn
      obtain ⟨y,hy,hn⟩ := hn
      have hp := norm_pos_iff.mpr hy
      let z := ‖y‖⁻¹ • y
      have hz : z ∈ U := by
        rw [show U = sphere (0:State) 1 by rfl,mem_sphere,dist_zero_right]
        unfold z
        rw [norm_smul,Real.norm_of_nonneg (by positivity),inv_mul_cancel₀ hp.ne']
      refine ⟨(t,⟨z,hz⟩),?_,rfl⟩
      change (S t).form z z ≤ 0
      unfold z
      rw [Scene.form_scale]
      rw [Scene.form_sym _ (hs t),Scene.form_scale]
      exact mul_nonpos_of_nonneg_of_nonpos (by positivity)
        (mul_nonpos_of_nonneg_of_nonpos (by positivity) hn)
    · rintro ⟨⟨t,z⟩,hz,rfl⟩
      intro ht
      have hn : z.val ≠ 0 := by
        have hu : z.val ∈ sphere (0:State) 1 := z.2
        rw [mem_sphere,dist_zero_right] at hu
        exact norm_ne_zero_iff.mp (hu.trans_ne one_ne_zero)
      exact not_lt_of_ge hz (ht z hn)
  exact isClosed_compl_iff.mp (by rw [heq];exact he')

lemma Moving.closed_semi (h : Moving S) : IsClosed {t | (S t).Semi} := by
  simp only [Scene.Semi,setOf_forall]
  exact isClosed_iInter fun y => isClosed_le continuous_const (h.form (continuous_const (y:=y)))

lemma Moving.everywhere [PreconnectedSpace T] (h : Moving S) (hs : ∀ t,(S t).Symmetric)
    (hc : ∀ t, (S t).Semi → (S t).Strong) (t₀ : T) (h₀ : (S t₀).Semi) :
    ∀ t, (S t).Semi := by
  have he : {t | (S t).Strong} = {t | (S t).Semi} :=
    Set.ext fun t => ⟨fun hs => Scene.Strong.semi hs,hc t⟩
  have hu : IsClopen {t | (S t).Semi} := ⟨h.closed_semi,he ▸ h.open_strong hs⟩
  rcases isClopen_iff.mp hu with he|he
  · exact (Set.nonempty_iff_ne_empty.mp ⟨t₀,h₀⟩ he).elim
  · exact fun t => Set.eq_univ_iff_forall.mp he t

end PlanarStar
