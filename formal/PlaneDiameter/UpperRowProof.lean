import PlaneDiameter.UpperRowCheck
import PlaneDiameter.Tables

/-! Soundness of the integer row test for the actual real mean-distance
upper comparison. -/

namespace PlaneDiameter.UpperRowProof

open UpperDistance UpperCoordinates UpperRowCheck Finset
open scoped BigOperators

theorem mapped_sum_fold {α : Type*} (g : α → ℤ) (xs : List α) (a : ℤ) :
    xs.foldl (fun s x => s + g x) a = a+(xs.map g).sum := by
  induction xs generalizing a with
  | nil => simp
  | cons x xs ih => simp [ih,add_assoc]

theorem ofFn_sum {N : ℕ} (g : Fin N → ℤ) :
    (List.ofFn g).sum = ∑ i, g i := by
  induction N with
  | zero => simp
  | succ n ih =>
    rw [List.ofFn_succ, List.sum_cons,Fin.sum_univ_succ,ih]

private theorem array_fold {α : Type*} (g : α → ℤ) (xs : Array α) :
    xs.foldl (fun s x => s+g x) 0 = ∑ i : Fin xs.size, g xs[i.val] := by
  rw [← Array.foldl_toList,mapped_sum_fold,zero_add,← List.ofFn_getElem_eq_map,ofFn_sum]
  simp

theorem range_fold (g : ℕ → ℤ) (N : ℕ) :
    (Array.range N).foldl (fun s x => s+g x) 0 = ∑ i : Fin N, g i.val := by
  rw [array_fold]
  let e : Fin N ≃ Fin (Array.range N).size := finCongr Array.size_range.symm
  calc
    _ = ∑ i : Fin N, g (Array.range N)[(e i).val] := (Equiv.sum_comp e _).symm
    _ = _ := by
      apply sum_congr rfl
      intro i _
      simp [e]

def wgt (z : Array ℤ) (i : Fin z.size) : ℤ := z[i.val]!
def matrix (p : Array (ℤ × ℤ)) (z : Array ℤ) (i j : Fin z.size) : ℤ :=
  pointDist p[i.val]! p[j.val]!

private theorem rowDot_eq (p : Array (ℤ × ℤ)) (z : Array ℤ) (i : Fin z.size) :
    rowDot p z i = gross (matrix p z) (wgt z) i := by
  rw [rowDot,range_fold]
  rfl

private theorem allRows_exact (p : Array (ℤ × ℤ)) (z : Array ℤ) (i : Fin z.size) :
    (allRows p z)[i.val]! = rowDot p z i := by
  unfold allRows
  rw [getElem!_pos _ _ (by simp [i.isLt]),Array.getElem_map]
  simp

private theorem fee_exact (p : Array (ℤ × ℤ)) (z : Array ℤ) :
    signedFee (allRows p z) z = fee (matrix p z) (wgt z) := by
  rw [signedFee,range_fold]
  unfold fee
  apply sum_congr rfl
  intro i _
  rw [allRows_exact,rowDot_eq]
  rfl

theorem row_sound {n : ℕ} {f r : ℤ} (h : rowOK n f r = true) :
    ((2*Q*r-f : ℤ):ℝ)/((T:ℝ)*(Q:ℝ)^2) + error ≤ budget - stamp n/500 := by
  have hi := of_decide_eq_true h
  have hR : ((((2*mass*r-f)*10^11 : ℤ):ℝ)) ≤
      ((boundNum n * resolution * mass^2 : ℤ):ℝ) := by exact_mod_cast hi
  unfold mass resolution boundNum at hR
  unfold Q T error budget stamp
  push_cast at hR ⊢
  norm_num at hR ⊢
  linarith

/-- Passing the actual integer checker, together with the verified
rounded coordinates of a finite grid, gives the manuscript's
`UpperTest` at its stated budget threshold. -/
theorem upper_sound (n : ℕ) (p : Array (ℤ × ℤ)) (z : Array ℤ)
    (y : Fin z.size → ℂ) (h : upperCheck n p z = true)
    (hy : ∀ i, ‖y i - scaled p[i.val]!‖ ≤ 3/(outputScale:ℝ)) :
    UpperTest (Set.range y) (budget - stamp n/500) := by
  simp only [upperCheck,upperCheckGivenRows,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq] at h
  have hmass : z.foldl (·+·) 0 = mass := h.1.1.2
  have hsize : z.foldl (fun acc v => acc+(v.natAbs:ℤ)) 0 ≤ 2*mass := h.1.2
  have hrow : (allRows p z).all (rowOK n (signedFee (allRows p z) z)) = true := h.2
  refine ⟨⟨Fin z.size,inferInstance,wgt z,matrix p z,y,rfl,?_,?_,?_,?_⟩⟩
  · rw [array_fold] at hmass
    change ∑ i : Fin z.size, z[i.val]! = Q
    simpa [mass,Q,getElem!_pos] using hmass
  · rw [array_fold] at hsize
    change (∑ i : Fin z.size, |z[i.val]!|) ≤ 2*Q
    simpa [mass,Q,getElem!_pos,Int.natCast_natAbs] using hsize
  · intro i j
    have hh := matrix_error outputScale (by decide) p[i.val]! p[j.val]! (y i) (y j) (hy i) (hy j)
    simpa [dm,mat,matrix,T,outputScale] using hh
  · intro i
    have hi : (allRows p z)[i.val]! ∈ allRows p z := by
      rw [getElem!_pos _ _ (by simp [allRows,i.isLt])]
      exact Array.getElem_mem _
    have hr := Array.all_eq_true_iff_forall_mem.mp hrow _ hi
    rw [allRows_exact,rowDot_eq,fee_exact] at hr
    exact row_sound hr

end PlaneDiameter.UpperRowProof
