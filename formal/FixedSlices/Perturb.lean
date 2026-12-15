import FixedSlices.Achieve

/-! A vanishing proportion of high-entropy letters makes the pressure inequality strict. -/
noncomputable section
namespace FixedSlices
open SimilarityDimension Module Filter Topology Finset
open scoped Classical
open PadicOverlap PadicOverlap.Law DiagonalOverlap DiagonalDimension
universe u
variable {A B C : Type u} [Fintype A] [Fintype B] [Fintype C]
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]


variable (D : SIFS A E)

def raw : Block A A where
  μ := D.μ
  pos := D.pos
  word := fun a => [a]
  Tag := PUnit
  tag := fun _ => PUnit.unit
  size := fun _ _ _ => rfl
  decode := fun _ _ _ he => (List.cons.inj he).1

lemma raw_code : (raw D).RealCode := by intro a; exact List.cons_ne_nil _ _

lemma raw_time : (raw D).dur D = D.chi := by
  simp only [Block.dur,raw,SIFS.rat,mul_one,SIFS.chi]
  rfl

lemma raw_gain : (raw D).credit = D.μ.H id := by
  simp only [Block.credit,raw,H_const,sub_zero]

variable [FiniteDimensional ℝ E] {d : ℝ}

/-- We only ask for an approximation by finite *unmarked* word systems, with
no fixed alphabet. -/
def Near (d : ℝ) := ∀ t : ℝ, 0 < t → ∃ (B : Type u) (_ft : Fintype B) (p : Block A B)
  (hp : p.RealCode), (d-t)*p.dur D < p.credit ∧ d-t < (p.sys D hp).dim

lemma perturb (hd : 0 ≤ d) (hs : d*D.chi < D.μ.H id) (h : Near D d)
    (t : ℝ) (ht : 0 < t) : ∃ l : Plan D d, d-t < l.sys.dim := by
  let c := t / (2*(d+1))
  have hc : 0 < c := by unfold c; positivity
  have hct : c*d < t/2 := by
    have hc' : c*(d+1) = t/2 := by
      unfold c
      have hne : d+1 ≠ 0 := by positivity
      field_simp
    linarith
  let b := c / D.chi
  have hb : 0 < b := div_pos hc D.chi_pos
  have eb : b*D.chi = c := div_mul_cancel₀ _ D.chi_pos.ne'
  let u := min (t/2) (b*(D.μ.H id-d*D.chi))
  have hu : 0 < u := lt_min (by positivity) (mul_pos hb (by linarith))
  obtain ⟨B,ft,p,hp,hg,hz⟩ := h u hu
  let a := (p.dur D)⁻¹
  have hm : 0 < p.dur D := (p.sys D hp).chi_pos
  have ha : 0 < a := inv_pos.mpr hm
  have ea : a*p.dur D = 1 := inv_mul_cancel₀ hm.ne'
  refine p.obtain_plan D (raw D) hp (raw_code D) ha hb ?_ ?_
  · rw [raw_time,raw_gain,ea]
    have eg := mul_lt_mul_of_pos_left hg ha
    rw [mul_left_comm,ea,mul_one] at eg
    have e : u ≤ b*(D.μ.H id-d*D.chi) := min_le_right _ _
    linarith only [e,eg]
  rw [ea,raw_time,eb]
  rw [SIFS.dim,lt_div_iff₀ (p.sys D hp).chi_pos] at hz
  have ez := mul_lt_mul_of_pos_left hz ha
  change a*((d-u)*p.dur D) < _ at ez
  rw [mul_left_comm,ea,mul_one] at ez
  have e : u ≤ t/2 := min_le_left _ _
  linarith only [ez,e,hct,mul_nonneg ht.le hc.le,
    mul_nonneg hb.le ((raw D).sys D (raw_code D)).s_nn]

end FixedSlices
