import LayerTree.Bridge
import LayerTree.Slots

/-! Greedy composition of inspections. The pivot is the first
remaining quotient to be exhausted. -/
namespace LayerTree
open LayerPacking Submodule Function TwinFiltration.Tensor LayerCriterion
noncomputable section
universe w j v
variable {ι : Type j} [Fintype ι] {X : ι → Type v} [∀ i, AddCommGroup (X i)]
  [∀ i, Finite (X i)] {W : Type w} [AddCommGroup W] {p d e t m n : ℕ}
  {T : MultilinearMap ℤ X W} {U K : ∀ i, Submodule ℤ (X i)}
  {x y : ∀ i, X i} {S : Finset ι} {i : ι}

def Policy (p : ℕ) (U K : ∀ i, Submodule ℤ (X i)) (S : Finset ι) (d : ℕ) : Prop :=
  (∀ i ∈ S, depth p d (K i) ≤ release p d (U i)) ∧
  ∀ {W : Type w} [AddCommGroup W] (T : MultilinearMap ℤ X W)
    (x : ∀ i, X i) (t : ℕ), d ≤ t → Ready T U p d S x →
    (∀ i ∈ S, p^t • x i ∈ K i) → p^t • T x = 0

omit [Fintype ι] [∀ i, Finite (X i)] in
lemma exhausted {A : Type*} [AddCommGroup A] [Finite A]
    (hp : p.Prime) (hA : Primary p A) {R : Submodule ℤ A} (s : Peaks p R {e}) :
    ∀ y : A, p^e • y ∈ R := by
  obtain ⟨a,ha⟩ := integral_cod hp hA R
  have h : depth p a R ≤ depth p e R := by
    refine from_peaks hp hA s (fun _ hx => R.nsmul_mem hx _) ?_
    intro l hl y hy
    rw [Finset.mem_singleton] at hl
    subst l
    exact (depth p e R).nsmul_mem hy _
  rw [top_depth_lt hp hA R (n:=a) (by linarith)] at h
  exact fun y => h (Submodule.mem_top : y ∈ (⊤ : Submodule ℤ A))

omit [Fintype ι] in
lemma Policy.pivot [DecidableEq ι] (hp : p.Prime) (hX : ∀ i, Primary p (X i))
    {a : ι → ℕ} (hi : i ∉ S)
    (h : ∀ j ∈ insert i S, Peaks p (release p d (U j)) {a j})
    (l : ∀ j ∈ S, a i ≤ a j)
    (cut : ∀ j ∈ insert i S, depth p d (K j) ≤ release p d (U j))
    {J : ∀ j, Submodule ℤ (X j)} (hJ : ∀ j ∈ S, K j ≤ J j)
    (tail : Policy.{w} p U J S (d+a i)) :
    Policy.{w} p U K (insert i S) d := by
  refine ⟨cut,?_⟩
  intro W _ T x t dt ready test
  have ki := Finset.mem_insert_self i S
  by_cases lt : d+a i ≤ t
  · have r := ready.step hi (y:=x i) (exhausted hp (hX i) (h i ki) (x i))
    rw [update_eq_self] at r
    exact tail.2 T x t lt r (fun j hj => hJ j hj (test j (Finset.mem_insert_of_mem hj)))
  have lt' := (lt_of_not_ge lt).le
  have early (j) (hj : j ∈ insert i S) : x j ∈ depth p (t-d) (release p d (U j)) := by
    apply depth_mono (cut j hj)
    rw [←depth_add,Nat.add_sub_of_le dt];exact test j hj
  have late (j) (hj : j ∈ S) : x j ∈ release p (d+a i) (U j) :=
    tail.1 j hj (depth_incr (J j) lt' (show x j ∈ depth p t (J j)
      from hJ j hj (test j (Finset.mem_insert_of_mem hj))))
  refine first (L:=fun j => {a j}) hp (hX i) hi dt lt' ready (h i ki)
    (by simp) (early i ki) late ?_
  intro y hy
  refine bridge (L:=fun j => {a j}) hp hX dt lt' hy
    (fun j hj => h j (Finset.mem_insert_of_mem hj)) ?_ ?_ ?_
  · intro j hj u hu
    rw [Finset.mem_singleton.mp hu];exact l j hj
  · intro j hj
    rw [update_of_ne (show j ≠ i by rintro rfl;exact hi hj)]
    exact early _ (Finset.mem_insert_of_mem hj)
  intro j hj
  rw [update_of_ne (show j ≠ i by rintro rfl;exact hi hj)]
  exact late _ hj

end
end LayerTree
