import NullWindow.Cluster

noncomputable section
namespace NullWindow
open Finset Function Module ExteriorSieve FactorialThreshold
open scoped Classical

variable {K V W : Type} [Field K] [AddCommGroup V] [Module K V]
  [AddCommGroup W] [Module K W] {k h r a d n : ℕ}


variable {s t : Finset (Submodule K V)} {A H T : Submodule K V}

lemma germ_anti (hT : T ≤ H) (k : ℕ) :
    germ H (k+1) ≤ germ T (k+1) :=
  fun _ hf => germ_mem.mpr fun x hx =>
    below hT k (germ_mem.mp hf x (hT hx))

lemma opposite (f : Alt K V (k+2)) (x y : V) :
    (f.curryLeft x).curryLeft y = - (f.curryLeft y).curryLeft x := by
  have h := f.curryLeft_same (x+y)
  rw [map_add f.curryLeft,map_add] at h
  change ((f.curryLeft x).curryLeft x + (f.curryLeft y).curryLeft x) +
    ((f.curryLeft x).curryLeft y + (f.curryLeft y).curryLeft y) = 0 at h
  rw [f.curryLeft_same,f.curryLeft_same,zero_add,add_zero] at h
  exact eq_neg_of_add_eq_zero_right h

variable [FiniteDimensional K V]

lemma strip_separate (hH : H ⊔ A = ⊤) {f : Alt K V (k+1)}
    (hf : f ∈ strip H (k+1)) (hf' : f ∈ strip A (k+1)) : f = 0 := by
  have hh : f ∈ strip (⊤ : Submodule K V) (k+1) := by
    rw [←hH,←strip_cap]
    exact ⟨hf,hf'⟩
  by_contra h
  have h1 := height hh h
  have h2 := cod_add (⊤ : Submodule K V)
  simp at h2
  omega

lemma germ_perp (hH : H ⊔ A = ⊤) {f : Alt K V (k+3)}
    (hf : f ∈ germ H (k+2)) (hf' : f ∈ germ A (k+2)) :
    f ∈ strip H (k+3) := by
  apply in_strip.mpr
  intro x hx
  have hu := germ_mem.mp hf x hx
  apply LinearMap.mem_ker.mpr
  apply strip_separate hH hu
  apply in_strip.mpr
  intro y hy
  apply LinearMap.mem_ker.mpr
  apply strip_separate hH (factor hu y)
  rw [opposite]
  exact Submodule.neg_mem _ (factor (germ_mem.mp hf' y hy) x)

/-- No mixed component with at least two factors in one direct piece
can also live in the corresponding layer of its complement. -/
theorem germ_disjoint (hH : H ⊔ A = ⊤) (k : ℕ) :
    Disjoint (germ H (k+2)) (germ A (k+2)) := by
  apply disjoint_iff_inf_le.mpr
  intro f hf
  change f = 0
  exact strip_separate hH (germ_perp hH hf.1 hf.2)
    (germ_perp ((sup_comm A H).trans hH) hf.2 hf.1)


end NullWindow
end
