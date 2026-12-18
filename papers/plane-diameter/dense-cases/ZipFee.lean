import PlaneDiameter.UpperDistanceCert

namespace FinchShards
open PlaneDiameter.UpperRowCheck PlaneDiameter.UpperRowProof

theorem signedFee_zip (r z : Array Int) (h : z.size=r.size) :
    signedFee r z = (List.zipWith (·*·) z.toList r.toList).sum := by
  unfold signedFee
  rw [← Array.foldl_toList,Array.toList_range,mapped_sum_fold,zero_add]
  congr 1
  apply List.ext_getElem
  · simp [h]
  · intro i h₁ h₂
    have hz : i < z.size := by simpa only [List.length_map,List.length_range] using h₁
    have hr : i < r.size := h ▸ hz
    simp only [List.getElem_map,List.getElem_range,List.getElem_zipWith,
      getElem!_pos z i hz,getElem!_pos r i hr,Array.getElem_toList]

end FinchShards
