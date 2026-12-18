import PlaneDiameter.UpperFastCheck
import PlaneDiameter.UpperRowProof

namespace PlaneDiameter.UpperFastProof

open UpperDistance UpperRowCheck UpperFastCheck UpperRowProof Finset
open scoped BigOperators

private theorem zip_ofFn_eq (p : Array (ℤ×ℤ)) (z : Array ℤ) (hs : p.size=z.size) :
    p.toList.zip z.toList = List.ofFn (fun i : Fin z.size => (p[i.val]!,z[i.val]!)) := by
  have hl : (p.toList.zip z.toList).length = z.size := by simp [hs]
  apply List.ext_getElem (by simpa using hl)
  intro i h₁ h₂
  have hz : i < z.size := by omega
  have hp : i < p.size := by omega
  simp only [List.getElem_zip,Array.getElem_toList,List.getElem_ofFn]
  rw [getElem!_pos p i hp,getElem!_pos z i hz]

private theorem zip_row_eq (p : Array (ℤ×ℤ)) (z : Array ℤ) (hs : p.size=z.size)
    (i : ℕ) :
    fastRow (p.toList.zip z.toList) p[i]! = rowDot p z i := by
  rw [fastRow,zip_ofFn_eq p z hs,mapped_sum_fold,zero_add,List.map_ofFn,ofFn_sum,rowDot,range_fold]
  rfl

theorem fast_rows_eq (p : Array (ℤ×ℤ)) (z : Array ℤ) (hs : p.size=z.size) :
    fastRows p z = allRows p z := by
  apply Array.ext
  · simp [fastRows,allRows,hs]
  · intro i h₁ h₂
    have hp : i < p.size := by simpa [fastRows] using h₁
    have hz : i < z.size := by omega
    simp only [fastRows,allRows,List.getElem_toArray,List.getElem_map,Array.getElem_toList,
      Array.getElem_map,Array.getElem_range]
    have hg : p[i]'hp = p[i]! := (getElem!_pos p i hp).symm
    rw [hg,zip_row_eq p z hs]

theorem check_eq (n : ℕ) (p : Array (ℤ×ℤ)) (z : Array ℤ) :
    fastCheck n p z = upperCheck n p z := by
  by_cases hs : p.size=z.size
  · rw [fastCheck,upperCheck,fast_rows_eq p z hs]
  · have hb : (p.size == z.size) = false := by
      by_cases ht : (p.size == z.size) = true
      · exact False.elim (hs (beq_iff_eq.mp ht))
      · exact Bool.eq_false_of_not_eq_true ht
    simp [fastCheck,upperCheck,upperCheckGivenRows,hb]

end PlaneDiameter.UpperFastProof
