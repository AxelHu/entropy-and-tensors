import SpectralResidue.Ray

/-! A deficient residue is detected at every positive finite scale. -/
namespace SpectralResidue.Ray
open Filter Topology
variable (R : Ray)

lemma bound_generic {u : ℝ} (hu : 0 < u) : R.f u ≤ R.generic * u := by
  have h := (R.squeeze (s := 1/u) (by positivity)).2
  unfold price at h
  rw [one_div_one_div, one_div, inv_mul_le_iff₀ hu] at h
  simpa [mul_comm] using h

theorem rigid {s : ℝ} (hs : 0 < s) (h : R.price s = R.generic)
    {t : ℝ} (ht : 0 < t) : R.price t = R.generic := by
  refine le_antisymm (R.squeeze ht).2 ?_
  by_cases hts : t ≤ s
  · exact h ▸ R.antitone ht hts
  have hst : 1/t < 1/s := one_div_lt_one_div_of_lt hs (lt_of_not_ge hts)
  let w := 2*(1/s) - 1/t
  have hw : 0 < w := by unfold w; linarith [show 0 < 1/t by positivity]
  have hm := R.convex.2 (Set.mem_Ici.mpr (by positivity : (0:ℝ) ≤ 1/t))
    (Set.mem_Ici.mpr hw.le) (by positivity : (0:ℝ) ≤ 1/2)
    (by positivity : (0:ℝ) ≤ 1/2) (by ring)
  simp only [smul_eq_mul] at hm
  rw [show 1/2 * (1/t) + 1/2 * w = 1/s by unfold w; ring] at hm
  have he : R.f (1/s) = R.generic * (1/s) := by
    unfold price at h
    rw [← h]
    field_simp
  have he' : R.generic * (1/t) ≤ R.f (1/t) := by
    have hb := R.bound_generic hw
    unfold w at hb hm
    rw [he] at hm
    linarith
  unfold price
  calc
    _ = t * (R.generic * (1/t)) := by field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_left he' ht.le

theorem detected {s : ℝ} (hs : 0 < s) :
    R.price s < R.generic ↔ R.residue < R.generic := by
  refine ⟨fun h ↦ lt_of_le_of_lt (R.squeeze hs).1 h, ?_⟩
  intro h
  by_contra! hge
  have he := le_antisymm (R.squeeze hs).2 hge
  suffices R.generic ≤ R.residue from h.not_ge this
  exact le_ciInf fun x ↦ (R.rigid hs he (t := max x 1) (by positivity)).ge

end SpectralResidue.Ray
