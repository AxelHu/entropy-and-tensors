import WeakEmbeddings.Identification

/-! Bounded clustering from weak separation in the pointwise topology. -/

noncomputable section
namespace WeakEmbeddings
open Finset
open scoped Classical

open AffineEmbeddings

variable {F A : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {ψ : A → Sim F} {Y : Set F} {p q : Sim F} {s : ℝ}


variable [FiniteDimensional ℝ F] [Fintype A]

lemma CutProbes.clusters {Z : Finset F} {δ : ℝ}
    (h : CutProbes ψ Z δ) (hd : 0 < δ) (hy : Attr ψ Y) : Clusters ψ Y := by
  obtain ⟨L,hL,hbds⟩ := (Metric.isBounded_iff_exists_ge 0).mp
    ((Z.finite_toSet.isBounded).union hy.cp.isBounded)
  obtain ⟨b,_,hb,_,hm⟩ := hy.ratios
  obtain ⟨c,C,hc,hh⟩ := coloring (isCompact_closedBall (0 : Z → F) (L+1)) (mul_pos hb hd)
  apply clusters_of_unit
  refine ⟨#C,?_⟩
  intro s hs hs' x
  let Qualifies (a : Z → F) (v : List A) :=
    Cut ψ s v ∧ sampled Z s x (word ψ v) ∈ Metric.closedBall (0 : Z → F) (L+1) ∧
      c (sampled Z s x (word ψ v)) = a
  let g (a : Z → F) := if hz : ∃ v, Qualifies a v then hz.choose else []
  refine ⟨C.image (fun a => word ψ (g a)),card_image_le,?_⟩
  rintro v hv _ ⟨y,hmy,rfl⟩ hyx
  have hh' : sampled Z s x (word ψ v) ∈ Metric.closedBall (0 : Z → F) (L+1) :=
    sampled_bound hs hv.upper (fun _ hz => hbds (Or.inl hz) (Or.inr hmy)) hyx hL
  let a := c (sampled Z s x (word ψ v))
  have hex : ∃ w, Qualifies a w := ⟨v,hv,hh',rfl⟩
  have hg : Qualifies a (g a) := by unfold g; rw [dif_pos hex]; exact hex.choose_spec
  refine mem_image.mpr ⟨a,hc _ hh',?_⟩
  by_contra hn
  exact sampled_detect x hs (hg.1.lower (fun i => (hm i).1) hs') hd
    (hh _ hg.2.1 _ hh' hg.2.2) (h _ hs hs' _ _ hg.1 hv hn)

lemma WeakSeparation.clusters (h : WeakSeparation ψ) (hy : Attr ψ Y) : Clusters ψ Y := by
  obtain ⟨Z,δ,hd,h⟩ := h
  exact CutProbes.clusters (Z:=Z) (fun _ _ _ u v _ _ => h u v) hd hy

end WeakEmbeddings
