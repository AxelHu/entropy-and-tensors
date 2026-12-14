import LayerTree.Peaks

/-! A decision tree for the exponent needed to kill a multilinear
map after fixing some of its slots. There is no choice of bases. -/
namespace LayerTree
open LayerPacking Submodule Function TwinFiltration.Tensor LayerCriterion
noncomputable section
universe w j v
variable {ι : Type j} [Fintype ι] {X : ι → Type v} [∀ i, AddCommGroup (X i)]
  [∀ i, Finite (X i)] {W : Type w} [AddCommGroup W] {p d e t m n : ℕ}
  {T : MultilinearMap ℤ X W} {U K : ∀ i, Submodule ℤ (X i)}
  {x y : ∀ i, X i} {S : Finset ι} {i : ι}

def release (p d : ℕ) {A : Type*} [AddCommGroup A] (U : Submodule ℤ A) :=
  U ⊔ depth p d (⊥ : Submodule ℤ A)

def Ready (T : MultilinearMap ℤ X W) (U : ∀ i, Submodule ℤ (X i))
    (p d : ℕ) (S : Finset ι) (x : ∀ i, X i) :=
  ∀ z : ∀ i, X i, (∀ i ∈ S, z i ∈ U i) → (∀ i ∉ S, z i = x i) → p^d • T z = 0

variable [DecidableEq ι]

inductive Route (p : ℕ) (U K : ∀ i, Submodule ℤ (X i)) : Finset ι → ℕ → Prop
  | nil (d : ℕ) : Route p U K ∅ d
  | cons {i S d} (h : i ∉ S) (L : Finset ℕ)
      (cut : depth p d (K i) ≤ release p d (U i))
      (peaks : Peaks p (release p d (U i)) L)
      (skip : Route p U K S d)
      (move : ∀ l ∈ L, Route p U K S (d+l)) :
      Route p U K (insert i S) d

omit [Fintype ι] [∀ i, Finite (X i)] in
lemma Ready.release_at (h : Ready T U p d (insert i S) x)
    (z : ∀ i, X i) (hz : ∀ j ∈ S, z j ∈ U j) (he : ∀ j ∉ insert i S, z j = x j)
    (hr : z i ∈ release p d (U i)) : p^d • T z = 0 := by
  obtain ⟨a,ha,b,hb,q⟩ := Submodule.mem_sup.mp hr
  have h₁ : p^d • T (update z i a) = 0 := by
    refine h _ ?_ ?_
    · intro j hj
      rcases Finset.mem_insert.mp hj with rfl|hj
      · rwa [update_self]
      by_cases e : j = i
      · subst j;rwa [update_self]
      rw [update_of_ne e];exact hz j hj
    intro j hj
    rw [update_of_ne (show j ≠ i by simp_all)];exact he _ hj
  have h₂ : p^d • T (update z i b) = 0 := by
    change p^d • (T.toLinearMap z i) b = _
    rw [←map_nsmul,show p^d • b = 0 from hb,map_zero]
  calc
    _ = p^d • T (update z i (a+b)) := by rw [q,update_eq_self]
    _ = 0 := by rw [T.map_update_add,smul_add,h₁,h₂,zero_add]

omit [Fintype ι] [∀ i, Finite (X i)] in
lemma Ready.step (h : Ready T U p d (insert i S) x) (hi : i ∉ S)
    {y : X i} (hy : p^e • y ∈ release p d (U i)) :
    Ready T U p (d+e) S (update x i y) := by
  intro z hz he
  have h' := h.release_at (update z i (p^e • y))
    (by
      intro j hj
      rw [update_of_ne (show j ≠ i by rintro rfl;exact hi hj)]
      exact hz j hj)
    (by
      intro j hj
      have hji : j ≠ i := by intro eq;apply hj;rw [eq];exact Finset.mem_insert_self i S
      have hjs : j ∉ S := fun e => hj (Finset.mem_insert_of_mem e)
      rw [update_of_ne hji,he j hjs,update_of_ne hji])
    (by rw [update_self];exact hy)
  have eq : T (update z i (p^e • y)) = p^e • T z := by
    change (T.toLinearMap z i) _ = _
    rw [map_nsmul,MultilinearMap.toLinearMap_apply]
    have e' := he i hi
    rw [update_self] at e'
    rw [←e',update_eq_self]
  rwa [eq,←mul_smul,←pow_add] at h'

end
end LayerTree
