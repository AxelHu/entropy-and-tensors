import LayerTree.Shortest

/-! Absorb the shortest layer of a single slot. At the same time
enlarge the free torsion in every other slot. -/
namespace LayerTree
open LayerPacking Submodule Function TwinFiltration.Tensor LayerCriterion
noncomputable section
universe w j v
variable {ι : Type j} [Fintype ι] {X : ι → Type v} [∀ i, AddCommGroup (X i)]
  [∀ i, Finite (X i)] {W : Type w} [AddCommGroup W] {p d e t m n : ℕ}
  {T : MultilinearMap ℤ X W} {U K : ∀ i, Submodule ℤ (X i)}
  {x y : ∀ i, X i} {S : Finset ι} {i : ι}

open Finset

def ClosedAt (p d : ℕ) (U : ∀ i, Submodule ℤ (X i)) :=
  ∀ i, depth p d (⊥ : Submodule ℤ (X i)) ≤ U i

omit [∀ i, Finite (X i)] [Fintype ι] in
lemma ClosedAt.eq (h : ClosedAt p d U) (i : ι) : release p d (U i) = U i :=
  sup_eq_left.mpr (h i)

variable [DecidableEq ι]

def advance (p d e : ℕ) (U : ∀ i, Submodule ℤ (X i)) (i j : ι) :=
  if j=i then depth p e (U j) else release p (d+e) (U j)

omit [∀ i, Finite (X i)] [Fintype ι] in
lemma advance_le (p d e : ℕ) (U : ∀ i, Submodule ℤ (X i)) (i j : ι) :
    U j ≤ advance p d e U i j := by
  unfold advance
  split
  · exact fun _ hx => (U j).nsmul_mem hx _
  exact le_sup_left

omit [∀ i, Finite (X i)] [Fintype ι] in
lemma ClosedAt.advance (h : ClosedAt p d U) (i : ι) (e : ℕ) :
    ClosedAt p (d+e) (LayerTree.advance p d e U i) := by
  intro j
  unfold LayerTree.advance
  split
  · rw [depth_add];exact depth_mono (h j) _
  exact le_sup_right

omit [∀ i, Finite (X i)] in
lemma Ready.advance (h : Ready T U p d univ x) (i : ι) (e : ℕ) :
    Ready T (LayerTree.advance p d e U i) p (d+e) univ x := by
  intro z hz _
  let S := univ.erase i
  have hi : i ∉ S := notMem_erase _ _
  have r : Ready T U p d (insert i S) z := by
    have he : insert i S = univ := insert_erase (mem_univ i)
    rw [he];exact fun y hy _ => h y hy (by simp)
  have a : p^e • z i ∈ release p d (U i) := by
    have k := hz i (mem_univ _)
    rw [LayerTree.advance,if_pos rfl] at k
    exact Submodule.mem_sup_left k
  have b := r.step hi a
  rw [update_eq_self] at b
  apply b.finish
  intro j hj
  have k := hz j (mem_univ _)
  rwa [LayerTree.advance,if_neg (mem_erase.mp hj).1] at k

omit [Fintype ι] in
lemma charged (h : Short p U e) (i j : ι)
    {b : ℝ} (g : (d:ℝ)*dropP p (U j) ≤ n*b) (c : cod p (U j) ≤ b) :
    ((d+e:ℕ):ℝ)*dropP p (advance p d e U i j) ≤ ((n+1:ℕ):ℝ)*b := by
  have a := drop_anti (p:=p) (advance_le p d e U i j)
  push_cast
  linarith [mul_le_mul_of_nonneg_left a (by positivity : (0:ℝ) ≤ d+e),h.price j]

lemma shrinks
    (h : dropP p (depth p e (U i)) + 1 ≤ dropP p (U i))
    (d : ℕ) :
    (∑ j, dropP p (advance p d e U i j)) + 1 ≤ ∑ j, dropP p (U j) := by
  rw [←add_sum_erase _ _ (mem_univ i),←add_sum_erase univ (fun j => dropP p (U j)) (mem_univ i)]
  have u : ∑ j ∈ univ.erase i, dropP p (advance p d e U i j) ≤
      ∑ j ∈ univ.erase i, dropP p (U j) := by
    exact sum_le_sum (fun j _ => drop_anti (advance_le p d e U i j))
  rw [show advance p d e U i i = depth p e (U i) by simp [advance]]
  linarith

end
end LayerTree
