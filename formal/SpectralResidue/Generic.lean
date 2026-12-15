import SpectralResidue.Ray

/-! The generic fibre as a genuine vanishing-scale limit. -/
namespace SpectralResidue.Ray
open Filter Topology
variable (R : Ray)

theorem tendsto_generic : Tendsto R.price (𝓝[>] 0) (𝓝 R.generic) := by
  refine tendsto_order.mpr ⟨?_, ?_⟩
  · intro b hb
    obtain ⟨s,hs⟩ := exists_lt_of_lt_ciSup hb
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
      (gt_mem_nhds (by positivity : (0:ℝ) < 1/max s 1))] with t ht hts
    exact lt_of_lt_of_le hs <| R.antitone ht (le_of_lt hts)
  · intro b hb
    filter_upwards [self_mem_nhdsWithin] with t ht
    exact lt_of_le_of_lt (R.squeeze ht).2 hb

end SpectralResidue.Ray
