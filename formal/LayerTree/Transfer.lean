import LayerTree.Advance

/-! Recursive step of the rank budget. One and the same inspection
is used on the two adjacent intervals. -/
namespace LayerTree
open LayerPacking Submodule Function TwinFiltration.Tensor LayerCriterion
noncomputable section
universe w j v
variable {ι : Type j} [Fintype ι] {X : ι → Type v} [∀ i, AddCommGroup (X i)]
  [∀ i, Finite (X i)] {W : Type w} [AddCommGroup W] {p d e t m n : ℕ}
  {T : MultilinearMap ℤ X W} {U K : ∀ i, Submodule ℤ (X i)}
  {x y : ∀ i, X i} {S : Finset ι} {i : ι}

open Finset

lemma Policy.transfer [DecidableEq ι] (hp : p.Prime) (hX : ∀ i, Primary p (X i))
    (cl : ClosedAt p d U) (s : Short p U e)
    (cut : ∀ j, depth p d (K j) ≤ release p d (U j))
    {J : ∀ j, Submodule ℤ (X j)} (kj : ∀ j, K j ≤ J j)
    (tail : Policy.{w} p (advance p d e U i) J univ (d+e)) :
    Policy.{w} p U K univ d := by
  refine ⟨fun j _ => cut j,?_⟩
  intro W _ T x t dt ready test
  by_cases lt : d+e ≤ t
  · exact tail.2 T x t lt (ready.advance i e) (fun j hj => kj j (test j hj))
  have lt' := (lt_of_not_ge lt).le
  have early (j) : x j ∈ depth p (t-d) (release p d (U j)) := by
    apply depth_mono (cut j)
    rw [←depth_add,Nat.add_sub_of_le dt];exact test j (mem_univ _)
  let S := univ.erase i
  have hi : i ∉ S := notMem_erase _ _
  have late (j) (hj : j ∈ S) : x j ∈ release p (d+e) (U j) := by
    have a := tail.1 j (mem_univ j) (depth_incr (J j) lt'
      (show x j ∈ depth p t (J j) from kj j (test j (mem_univ _))))
    rwa [(cl.advance i e).eq,advance,if_neg (mem_erase.mp hj).1] at a
  have r : Ready T U p d (insert i S) x := by
    rwa [show insert i S = univ from insert_erase (mem_univ i)]
  obtain ⟨L,h,g⟩ := s.spectra hp hX
  have h' (j) : Peaks p (release p d (U j)) (L j) := by rw [cl.eq];exact h j
  refine first (L:=L) hp (hX i) hi dt lt' r (h' i) (g i) (early i) late ?_
  intro y hy
  refine bridge (L:=L) hp hX dt lt' hy (fun j _ => h' j) (fun j _ => g j) ?_ ?_
  · intro j hj
    rw [update_of_ne (show j ≠ i by rintro rfl;exact hi hj)]
    exact early _
  intro j hj
  rw [update_of_ne (show j ≠ i by rintro rfl;exact hi hj)]
  exact late _ hj

omit [∀ i, Finite (X i)] in
lemma Policy.finished (u : ∀ i, U i = ⊤) (d : ℕ) : Policy.{w} p U U univ d := by
  refine ⟨?_,?_⟩
  · intro j _;rw [release,u,top_sup_eq];exact le_top
  intro W _ T x t dt r _
  have h := r x (fun j _ => by rw [u];exact Submodule.mem_top) (by simp)
  obtain ⟨l,hl⟩ := Nat.exists_eq_add_of_le' dt
  rw [hl,pow_add,mul_smul,h,smul_zero]

end
end LayerTree
