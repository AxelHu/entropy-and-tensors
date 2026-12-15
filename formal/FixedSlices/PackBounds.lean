import FixedSlices.Separated

/-! Sharp packing bounds in the attractor and in one exact quotient label. -/
noncomputable section
namespace FixedSlices
open SimilarityDimension Module Filter Topology Finset
open scoped Classical
open PadicOverlap PadicOverlap.Law DiagonalOverlap DiagonalDimension
universe u
variable {A B C : Type u} [Fintype A] [Fintype B] [Fintype C]
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]


namespace Pack
variable [Nonempty B] {D : SIFS A E} (p : Pack D B) {n : ℕ}

open MeasureTheory
variable [FiniteDimensional ℝ E]

lemma dim : p.sys.dim = Real.log (Fintype.card B)/p.length := by
  rw [SIFS.dim,p.s,p.time]

lemma minimum : IsLeast p.sys.Scores p.sys.dim := by
  refine ⟨⟨⊥,p.sys.stable_bot,le_antisymm (p.sys.down_score _ _) ?_⟩,?_⟩
  · let q := p.sys.down ⊥ p.sys.stable_bot
    have h : q.rate ≤ q.h := by
      have he := q.exact_sub.lim_le_div q.exact_bdd (one_ne_zero : (1:ℕ) ≠ 0)
      simpa only [Nat.cast_one,div_one,one_mul] using he.trans
        (div_le_div_of_nonneg_right (q.exact_cap 1) (Nat.cast_nonneg _))
    have hh : q.h = Real.log (Fintype.card B) := uniform_H
    rw [finrank_bot,Nat.cast_zero,zero_add,SIFS.dim,p.s]
    exact div_le_div_of_nonneg_right (h.trans hh.le) p.sys.chi_pos.le
  · rintro _ ⟨V,h,rfl⟩
    exact p.sys.down_score V h

lemma cap {X : Set E} (hk : IsCompact X) (hn : X.Nonempty)
    (h : ∀ a, Set.MapsTo (D.letter a) X X) {d : ℝ} (hd : 0 ≤ d)
    (he : dimH X ≤ ENNReal.ofReal d) :
    Real.log (Fintype.card B) ≤ d * p.length := by
  letI : MeasurableSpace E := borel E
  letI : BorelSpace E := ⟨rfl⟩
  have hh := p.sys.supported hk.isClosed hn (fun x => p.letter x ▸ p.preserves h x)
  have hx : p.sys.measure X ≠ 0 := by
    intro hz
    have hy : ∀ᵐ x ∂p.sys.measure, x ∉ X := by simpa [ae_iff] using hz
    obtain ⟨x,hx,hnx⟩ := (hh.and hy).exists
    exact hnx hx
  have hm := (p.sys.formula_of_minimum p.minimum p.sys.fixed_point).2.2.1 X hx
  rw [p.dim] at hm
  exact (div_le_iff₀ p.length_pos).mp ((ENNReal.ofReal_le_ofReal_iff hd).mp (hm.trans he))

lemma stable {V : Submodule ℝ E} (h : D.Stable V) : p.sys.Stable V := by
  apply (p.sys.stable_iff _).mpr
  intro a x hx
  exact (turn_mem V _).mp ((stable_list D V h (p.word a)).symm ▸ hx)

lemma cap_label {V : Submodule ℝ E} (h : D.Stable V)
    (hc : ∀ x y z, p.map x z - p.map y z ∈ V) :
    Real.log (Fintype.card B) ≤ (finrank ℝ V : ℝ)*p.length := by
  let q := p.sys.down V (p.stable h)
  have hy : q.exactH 1 = 0 := by
    have he : (q.law 1).H q.F = (q.law 1).H (fun _ => ()) := by
      apply H_congr
      intro v w
      refine ⟨fun _ => rfl, fun _ => (p.sys.same_coset V (p.stable h) w v).mpr ?_⟩
      intro z
      simpa [List.ofFn_succ,p.letter] using hc (v 0) (w 0) z
    rw [SIFS.exactH,he,H_const]
  have hx : q.rate ≤ 0 := by
    simpa only [hy,zero_div] using
      q.exact_sub.lim_le_div q.exact_bdd (one_ne_zero : (1:ℕ) ≠ 0)
  have hu := p.sys.down_score V (p.stable h)
  rw [p.dim] at hu
  exact (div_le_iff₀ p.length_pos).mp (hu.trans
    (add_le_of_nonpos_right (div_nonpos_of_nonpos_of_nonneg hx p.sys.chi_pos.le)))

end Pack
end FixedSlices
