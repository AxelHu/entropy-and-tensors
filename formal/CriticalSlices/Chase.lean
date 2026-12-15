import CriticalSlices.Extract
import FixedSlices.Tower

/-! Each offending invariant direction sees a full-dimensional code with
a uniform gain in projection. -/
noncomputable section
namespace FixedSlices
open SimilarityDimension Module Filter Topology Finset
open scoped Classical
open PadicOverlap PadicOverlap.Law DiagonalOverlap DiagonalDimension
universe u
variable {A B C : Type u} [Fintype A] [Fintype B] [Fintype C]
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E]

variable {D : SIFS A E} {V W : Space E} {X : Set E} {d δ t : ℝ}

lemma chase (L : ℝ) (hδ : 0 < δ) (hw : D.Stable W)
    (hs : ∀ t : ℝ, 0 < t → ∃ i : Plan D d, d-t < i.sys.dim ∧ d + δ < i.sys.costV W)
    (hk : IsCompact X) (hx : X.Nonempty) (ha : ∀ a, Set.MapsTo (D.letter a) X X)
    (hd : 0 ≤ d) (he : dimH X ≤ ENNReal.ofReal d) (ht : 0 < t) :
    ∃ (C : Type u) (_ : Fintype C) (p : Pack D C), L ≤ p.length ∧
      p.Slim W (finrank ℝ W-δ/2) ∧ p.Wide ⊥ d t := by
  let θ := t / ((finrank ℝ W:ℝ)+1)
  have hθ : 0 < θ := by unfold θ; positivity
  have eθ : θ*((finrank ℝ W:ℝ)+1) = t := div_mul_cancel₀ _ (by positivity)
  have hu : θ*((finrank ℝ W:ℝ)-δ/2) ≤ t := by linarith only [eθ,hθ,mul_pos hθ hδ]
  obtain ⟨l,hl,hp⟩ := hs (θ*δ/4) (by positivity)
  have hv := (l.stable W).mpr hw
  obtain ⟨n,hn,hm,hc⟩ := ((eventually_gt_atTop (0:ℕ)).and
    ((small_fixed L l.sys.low_pos).and
      (Stripe.crossing _ W (gap D) hv hδ hθ hl hp))).exists
  obtain ⟨C,ft,p,ht',hs',he'⟩ := Stripe.extract (Encoding.multi D l.p l.hp n) hn hk hx ha hd he hθ hu hc
  rw [mul_comm] at hm
  refine ⟨C,ft,p,hm.le.trans ht',hs',he',fun x => ?_⟩
  have hx' : x ∈ p.pile ⊥ x := by simp [Pack.pile]
  have h₁ : (1:ℝ) ≤ (p.pile ⊥ x).card :=
    by exact_mod_cast card_pos.mpr ⟨x,hx'⟩
  apply le_trans _ h₁
  rw [Real.exp_le_one_iff,finrank_bot,Nat.cast_zero,zero_sub]
  exact mul_nonpos_of_nonpos_of_nonneg (by linarith) p.length_pos.le

theorem Gap.tower (hg : Gap D d V) (hk : IsCompact X) (hx : X.Nonempty)
    (ha : ∀ a, Set.MapsTo (D.letter a) X X)
    (hd : 0 ≤ d) (he : dimH X ≤ ENNReal.ofReal d) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ W, D.Stable W → ¬ W ≤ V → ∃ s : Tower D ⊥ d,
      ∀ i, (s.p i).Slim W (finrank ℝ W-ε) := by
  obtain ⟨δ,hδ,hh⟩ := hg
  refine ⟨δ/2,by positivity,fun W hw hn => ?_⟩
  have hs (t : ℝ) (ht : 0 < t) : ∃ i : Plan D d, d-t < i.sys.dim ∧ d + δ < i.sys.costV W := by
    obtain ⟨i,hi,hm⟩ := hh t ht
    exact ⟨i,hi,hm W hw hn⟩
  choose B f p hp using fun i : ℕ => chase 1 hδ hw hs hk hx ha hd he (t:=1/((i:ℝ)+1))
    (by positivity)
  obtain ⟨m,hm,ht⟩ := repeat_slow (fun i => (p i).length)
  let time : Pace := ⟨fun i => (p (m i)).length,fun i => 1/((m i:ℝ)+1),
    fun i => (hp (m i)).1,tendsto_one_div_add_atTop_nhds_zero_nat.comp hm,ht⟩
  exact ⟨⟨time,fun i => B (m i),fun i => p (m i),fun _ => rfl,fun i => (hp (m i)).2.2⟩,
    fun i => (hp (m i)).2.1⟩

end FixedSlices
