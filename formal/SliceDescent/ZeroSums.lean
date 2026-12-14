import SliceDescent.Forms

/-! A zero-sum array with independent diagonal weights has no nontrivial
left annihilators. This argument works for any finite abelian index
group, in any characteristic and any order. -/
namespace SliceDescent.ZeroSums
open Finset Module
noncomputable section
variable {K L J : Type*} [Field K] [Field L] [Algebra K L]
  [Fintype J] [AddCommGroup J] [DecidableEq J] {n : ℕ}
  {w : J → L} {T : (Fin (n+1) → J) → K}

def Pattern (w : J → L) (T : (Fin (n+1) → J) → K) : Prop :=
  ∀ u, algebraMap K L (T u) = if ∑ i, u i = 0 then ∏ i, w (u i) else 0

def Free (K : Type*) [Field K] [Algebra K L] (w : J → L) : Prop :=
  ∀ x : J → K, ∑ j, w j * algebraMap K L (x j) = 0 → x = 0

omit [AddCommGroup J] in
lemma Free.nonzero (h : Free K w) (i : J) : w i ≠ 0 := by
  intro hi
  have t : ∑ j, w j * algebraMap K L ((Pi.single i 1 : J → K) j) = 0 := by
    rw [Fintype.sum_eq_single i]
    · rw [hi,zero_mul]
    · intro j hj; simp [hj]
  simpa using congrFun (h _ t) i

abbrev head {V : Type*} (y : V) (x : Fin n → V) := Fin.cons (α := fun _ => V) y x

theorem recover (pt : Pattern w T) (fw : Free K w) (x : Fin n → J → K)
    (h : ∀ z, form T (head z x) = 0) :
    ∃ i, x i = 0 := by
  let c (j : J) := (w j)⁻¹
  have zero : ∑ j, c j * algebraMap K L (form T (head (Pi.single j 1) x)) = 0 := by
    simp [h]
  have e :
      ∏ i, ∑ j, w j * algebraMap K L (x i j) = 0 := by
    rw [← zero,Fintype.prod_sum]
    simp only [form,map_sum,mul_sum]
    conv_rhs => rw [sum_comm,← (Fin.consEquiv (fun _ : Fin (n+1) => J)).sum_comp,
      Fintype.sum_prod_type_right]
    apply sum_congr rfl
    intro u _
    change _ = ∑ a, ∑ j, c j * algebraMap K L
      (T (head a u) * ∏ i, head (Pi.single j 1) x i (head a u i))
    unfold Pattern at pt
    simp only [map_mul,pt,Fin.prod_univ_succ,Fin.sum_univ_succ,head,Fin.cons_zero,Fin.cons_succ]
    rw [Fintype.sum_eq_single (-(∑ i, u i))]
    · rw [Fintype.sum_eq_single (-(∑ i, u i))]
      · simp only [neg_add_cancel,if_true,Pi.single_eq_same,map_one,one_mul,map_prod,
          prod_mul_distrib,c]
        rw [← mul_assoc,← mul_assoc,inv_mul_cancel₀ (fw.nonzero _),one_mul]
      · intro j hj
        rw [Pi.single_eq_of_ne hj.symm,map_zero]
        simp
    · intro a ha
      simp [show a + ∑ i, u i ≠ 0 from fun h' => ha (eq_neg_of_add_eq_zero_left h')]
  obtain ⟨i,_,hi⟩ := prod_eq_zero_iff.mp e
  exact ⟨i,fw _ hi⟩

end
end SliceDescent.ZeroSums
