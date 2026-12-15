import FixedSlices.Moving

/-! Extraction of a common contact from the moving mixed systems. -/
noncomputable section
namespace FixedSlices
open SimilarityDimension Module Filter Topology Finset
open scoped Classical
open PadicOverlap PadicOverlap.Law DiagonalOverlap DiagonalDimension
universe u
variable {A B C : Type u} [Fintype A] [Fintype B] [Fintype C]
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E]

variable {D : SIFS A E} {d : ℝ}
namespace Plan
variable (i j : Plan D d)

lemma contact {a b z : ℝ} (ha : 0 < a) (hb : 0 < b)
    (ea : a*i.p.dur D = 1) (eb : b*j.p.dur D = 1) {k : ℕ}
    (hh : ∀ᶠ n in atTop, ∃ V, D.Stable V ∧ k ≤ finrank ℝ V ∧ i.Fits j a b z n V) :
    ∃ V, D.Stable V ∧ k ≤ finrank ℝ V ∧ i.sys.costV V + j.sys.costV V ≤ 2*z := by
  obtain ⟨N,hN⟩ := eventually_atTop.1 hh
  choose W hs hk he using fun n : ℕ => hN (n+N) (Nat.le_add_left _ _)
  obtain ⟨V,φ,hφ,h,hr⟩ := compact_shadows W
  have hv := D.stable_limit (V:=fun n => W (φ n)) h (fun n => hs _)
  have hr' : k ≤ finrank ℝ V := by
    obtain ⟨n,hn⟩ := hr.exists
    exact (hk _).trans_eq hn
  have hψ : StrictMono (fun n => φ n + N) := fun _ _ h' => Nat.add_lt_add_right (hφ h') N
  have hq := i.fits_limit j ha hb hv (fun n => W (φ n)) (fun n => hs _) hψ h hr
    (Eventually.of_forall (fun n => he (φ n)))
  rw [ea,eb] at hq
  refine ⟨V,hv,hr',?_⟩
  rw [i.sys.costV_eq _ ((i.stable _).mpr hv),j.sys.costV_eq _ ((j.stable _).mpr hv)]
  have ei (s : ℝ) : s / i.sys.chi = a*s := by
    rw [div_eq_iff i.sys.chi_pos.ne',mul_right_comm]
    change _ = a*i.p.dur D*s
    rw [ea,one_mul]
  have ej (s : ℝ) : s / j.sys.chi = b*s := by
    rw [div_eq_iff j.sys.chi_pos.ne',mul_right_comm]
    change _ = b*j.p.dur D*s
    rw [eb,one_mul]
  rw [ei,ej]
  linarith

lemma midpoint {k : ℕ} {t η : ℝ}
    (cap : ∀ l : Plan D d, l.sys.dim ≤ d)
    (hh : ∀ l : Plan D d, d-η < l.sys.costV ⊥ →
      ∃ V, D.Stable V ∧ k ≤ finrank ℝ V ∧ l.sys.costV V ≤ l.sys.costV ⊥ + t)
    (hi : d-η < i.sys.costV ⊥) (hj : d-η < j.sys.costV ⊥) :
    ∃ V, D.Stable V ∧ k ≤ finrank ℝ V ∧ i.sys.costV V + j.sys.costV V ≤ 2*(d+t) := by
  let a := (i.p.dur D)⁻¹
  let b := (j.p.dur D)⁻¹
  have ha : 0 < a := inv_pos.mpr i.time_pos
  have hb : 0 < b := inv_pos.mpr j.time_pos
  refine i.contact j ha hb (inv_mul_cancel₀ i.time_pos.ne') (inv_mul_cancel₀ j.time_pos.ne') ?_
  have hg : d*(a*i.p.dur D + b*j.p.dur D) < a*i.p.credit + b*j.p.credit := by
    linarith only [mul_lt_mul_of_pos_left i.gain ha,mul_lt_mul_of_pos_left j.gain hb]
  rw [i.sys.costV_bot,SIFS.dim,lt_div_iff₀ i.sys.chi_pos] at hi
  rw [j.sys.costV_bot,SIFS.dim,lt_div_iff₀ j.sys.chi_pos] at hj
  change (d-η)*i.p.dur D < (i.p.sys D i.hp).s at hi
  change (d-η)*j.p.dur D < (j.p.sys D j.hp).s at hj
  have hz : (d-η)*(a*i.p.dur D + b*j.p.dur D) < a*(i.p.sys D i.hp).s+b*(j.p.sys D j.hp).s := by
    linarith only [mul_lt_mul_of_pos_left hi ha,mul_lt_mul_of_pos_left hj hb]
  filter_upwards [i.p.mix_quality D j.p i.hp j.hp ha hb hg hz] with n hn
  obtain ⟨hp,hg',hz'⟩ := hn
  let l : Plan D d := ⟨_,i.p.mix D j.p a b n,hp,i.p.mix_marked D j.p a b n,hg'⟩
  obtain ⟨V,hv,hk,he⟩ := hh l (by rw [l.sys.costV_bot];exact hz')
  rw [l.sys.costV_bot] at he
  have he' := mul_le_mul_of_nonneg_right (he.trans (add_le_add (cap l) le_rfl)) l.time_pos.le
  refine ⟨V,hv,hk,?_⟩
  unfold Fits
  change _ ≤ (d+t-finrank ℝ V)*l.p.dur D
  have hr : _ ≤ l.p.read D V := i.p.mix_read D j.p a b V hv n
  linarith only [hr,he',l.cost_of_read V hv]

end Plan
end FixedSlices
