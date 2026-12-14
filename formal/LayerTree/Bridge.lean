import LayerTree.Descent

/-! Adjacent inspections. The second inspection can be omitted in
one pivot slot. Only a lower bound on the relevant lengths is needed. -/
namespace LayerTree
open LayerPacking Submodule Function TwinFiltration.Tensor LayerCriterion
noncomputable section
universe w j v
variable {ι : Type j} [Fintype ι] {X : ι → Type v} [∀ i, AddCommGroup (X i)]
  [∀ i, Finite (X i)] {W : Type w} [AddCommGroup W] {p d e t m n : ℕ}
  {T : MultilinearMap ℤ X W} {U K : ∀ i, Submodule ℤ (X i)}
  {x y : ∀ i, X i} {S : Finset ι} {i : ι}

omit [Fintype ι] [∀ i, Finite (X i)] in
lemma Ready.finish (h : Ready T U p d S x)
    (g : ∀ i ∈ S, x i ∈ release p d (U i)) : p^d • T x = 0 := by
  classical
  induction S using Finset.induction_on generalizing x with
  | empty => exact h _ (by simp) (by simp)
  | @insert i S hi ih =>
    have r := h.step (e:=0) hi (y:=x i)
      (by simpa using g i (Finset.mem_insert_self i S))
    rw [add_zero,update_eq_self] at r
    exact ih r (fun _ hj => g _ (Finset.mem_insert_of_mem hj))

variable [DecidableEq ι] {L : ι → Finset ℕ}

omit [Fintype ι] in
lemma first (hp : p.Prime) (hX : Primary p (X i)) (hi : i ∉ S) (dt : d ≤ t)
    (t' : t ≤ d+e) (h : Ready T U p d (insert i S) x)
    (s : Peaks p (release p d (U i)) (L i)) (hl : ∀ l ∈ L i, e ≤ l)
    (test : x i ∈ depth p (t-d) (release p d (U i)))
    (late : ∀ j ∈ S, x j ∈ release p (d+e) (U j))
    (skip : ∀ y : X i, Ready T U p d S (update x i y) → p^t • T (update x i y) = 0) :
    p^t • T x = 0 := by
  let f := T.toLinearMap x i
  let H := (p^t • f).ker
  have h₀ : release p d (U i) ≤ H := by
    intro y hy
    have a := h.step (e:=0) hi (y:=y) (by simpa using hy)
    rw [add_zero] at a
    exact skip y a
  have h₁ : depth p (t-d) (release p d (U i)) ≤ H := by
    refine from_peaks hp hX s h₀ ?_
    intro l ll y hy
    have k := hl l ll
    have r := (h.step (e:=l) hi (y:=y) hy).finish (by
      intro j hj
      rw [update_of_ne (show j ≠ i by rintro rfl;exact hi hj)]
      exact (sup_le_sup_left (depth_incr (p:=p) ⊥ (Nat.add_le_add_left k d)) (U j))
        (late j hj))
    change p^t • f (p^(l-(t-d)) • y) = 0
    rw [map_nsmul,←mul_smul,←pow_add,show t+(l-(t-d))=d+l by omega]
    exact r
  have h₂ : p^t • T (update x i (x i)) = 0 := h₁ test
  rwa [update_eq_self] at h₂

omit [Fintype ι] in
lemma bridge (hp : p.Prime) (hX : ∀ i, Primary p (X i)) (dt : d ≤ t)
    (t' : t ≤ d+e) (h : Ready T U p d S x)
    (s : ∀ j ∈ S, Peaks p (release p d (U j)) (L j))
    (hl : ∀ j ∈ S, ∀ l ∈ L j, e ≤ l)
    (test : ∀ j ∈ S, x j ∈ depth p (t-d) (release p d (U j)))
    (late : ∀ j ∈ S, x j ∈ release p (d+e) (U j)) : p^t • T x = 0 := by
  induction S using Finset.induction_on generalizing x with
  | empty =>
    have h' := h.finish (by simp)
    obtain ⟨l,hl⟩ := Nat.exists_eq_add_of_le' dt
    rw [hl,pow_add,mul_smul,h',smul_zero]
  | @insert i S hi ih =>
    have k := Finset.mem_insert_self i S
    refine first hp (hX i) hi dt t' h (s i k) (hl i k) (test i k)
      (fun j hj => late j (Finset.mem_insert_of_mem hj)) ?_
    intro y hy
    refine ih hy (fun j hj => s j (Finset.mem_insert_of_mem hj))
      (fun j hj => hl j (Finset.mem_insert_of_mem hj)) ?_ ?_
    · intro j hj
      rw [update_of_ne (show j ≠ i by rintro rfl;exact hi hj)]
      exact test j (Finset.mem_insert_of_mem hj)
    intro j hj
    rw [update_of_ne (show j ≠ i by rintro rfl;exact hi hj)]
    exact late j (Finset.mem_insert_of_mem hj)

end
end LayerTree
