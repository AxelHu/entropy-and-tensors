import CyclicCovers.Singlet

/-! Nonvanishing and exact box and degree for the determinant product. -/
namespace CyclicCovers
open Finset
variable {I : Type*} [Fintype I] [DecidableEq I]
variable {l a : Vec I} {m : ℕ} {f : Coef I} {i j : I}

omit [Fintype I] in
lemma dir_nn (i j : I) : 0 ≤ dir i j := by
  simp only [dir,Pi.single_apply]
  split <;> decide

lemma move_box (i j : I) (h : a - dir i ∈ box l) : a ∈ box (l + dir i + dir j) := by
  apply box_iff.mpr
  intro k
  have e := box_iff.mp h k
  have := dir_nn i k
  have := dir_nn j k
  simp only [Pi.sub_apply,Pi.add_apply] at *
  omega

lemma move_degree (i : I) (h : ∑ k, (a - dir i) k = (m:ℤ)) :
    ∑ k, a k = ((m+1:ℕ):ℤ) := by
  simp only [Pi.sub_apply,sum_sub_distrib,dir_sum] at h
  omega

lemma det_nonzero (s : Singlet l m f) (h : i ≠ j) :
    ∃ a, (xm i f - xm j f) a ≠ 0 := by
  obtain ⟨x,hx⟩ := s.nonzero
  let T := (box l).filter fun a => f a ≠ 0
  obtain ⟨a,ha,hm⟩ := exists_max_image T (fun a => a i)
    ⟨x,mem_filter.mpr ⟨s.support hx,hx⟩⟩
  have e : f (a + dir i - dir j) = 0 := by
    by_contra he
    have h' := hm _ (mem_filter.mpr ⟨s.support he,he⟩)
    rw [Pi.sub_apply,Pi.add_apply,dir_eq,dir_ne h.symm] at h'
    omega
  exact ⟨a+dir i,by rw [Pi.sub_apply,xm,xm,add_sub_cancel_right,e,sub_zero]
                    exact (mem_filter.mp ha).2⟩

theorem append_edge (s : Singlet l m f) (h : i ≠ j) :
    Singlet (l+dir i+dir j) (m+1) (xm i f - xm j f) := by
  refine ⟨det_nonzero s h,?_,?_,?_,?_⟩
  · intro b hb
    by_cases hi : f (b - dir i) = 0
    · have hj : f (b - dir j) ≠ 0 := by
        intro e; exact hb (by rw [Pi.sub_apply,xm,xm,hi,e,sub_zero])
      rw [add_right_comm]
      exact move_box j i (s.support hj)
    exact move_box i j (s.support hi)
  · intro b hb
    by_cases hi : f (b - dir i) = 0
    · have hj : f (b - dir j) ≠ 0 := by
        intro e; exact hb (by rw [Pi.sub_apply,xm,xm,hi,e,sub_zero])
      exact move_degree j (s.degree hj)
    exact move_degree i (s.degree hi)
  · intro b
    rw [up_sub,up_xm,add_right_comm l,up_xm,s.up_eq,s.up_eq,sub_right_comm b,sub_self]
  · intro b
    rw [down_sub,down_xm,down_xm,s.down_eq,s.down_eq,sub_self]

theorem singlet (h : Admissible l m) : ∃ f, Singlet l m f := by
  induction m generalizing l with
  | zero => rw [admissible_zero h]; exact start
  | succ m ih =>
    obtain ⟨i,j,e,he⟩ := peel h
    obtain ⟨g,hg⟩ := ih he
    have r := append_edge hg e
    rw [add_right_comm _ (dir i),sub_add_cancel,sub_add_cancel] at r
    exact ⟨_,r⟩

end CyclicCovers
