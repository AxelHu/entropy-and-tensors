import CountableCorner.Soft

/-! The evaluation with one distinguished axis fixed. -/
namespace CountableCorner
open Submodule Finset LayerCriterion
noncomputable section
variable {R X A W : Type*} [CommRing R] [AddCommGroup X] [Module R X]
    [AddCommGroup A] [Module R A] [AddCommGroup W] [Module R W]
    {f : X →ₗ[R] A}

abbrev Multi (R ι X W : Type*) [CommRing R] [AddCommGroup X] [Module R X]
    [AddCommGroup W] [Module R W] := MultilinearMap R (fun _ : ι => X) W
variable {ι : Type*} [DecidableEq ι] {i k : ι} {s : Finset ι} {T : Multi R ι X W}

def Remains (f : X →ₗ[R] A) (s : Finset ι) (T : Multi R ι X W) : Prop :=
  ∀ (r : R) (x : ι → X), (∀ k ∈ s, r • f (x k) = 0) → r • T x = 0

namespace Atlas
variable (b : Atlas f)

def atAxis (i : ι) (s : Finset ι) (x : ι → X) (j : ℕ) : ι → X :=
  Function.update (fun k => if k ∈ s then b.cut j (x k) else x k) i (b.u j)

def eval (i : ι) (s : Finset ι) (T : Multi R ι X W) (x : ι → X) (j : ℕ) := T (b.atAxis i s x j)

lemma at_same (i : ι) (s : Finset ι) (x : ι → X) (j : ℕ) (a : X) :
    b.atAxis i s (Function.update x i a) j = b.atAxis i s x j := by
  funext k
  by_cases e : k = i
  · subst k; simp [atAxis]
  simp [atAxis,e]

lemma at_other (ki : k ≠ i) (s : Finset ι) (x : ι → X) (j : ℕ) (a : X) :
    b.atAxis i s (Function.update x k a) j =
    Function.update (b.atAxis i s x j) k (if k ∈ s then b.cut j a else a) := by
  funext l
  by_cases e : l = k
  · subst l; simp [atAxis,ki]
  by_cases z : l = i
  · subst l; simp [atAxis,Ne.symm ki]
  simp [atAxis,e,z]

lemma at_zero (i : ι) (x : ι → X) (j : ℕ) {r : R} (hr : r • f (b.u j) = 0) (k : ι) (hk : k ∈ insert i s) :
    r • f (b.atAxis i s x j k) = 0 := by
  by_cases e : k = i
  · subst k; simpa [atAxis] using hr
  simpa [atAxis,e,(mem_insert.mp hk).resolve_left e] using b.short j hr (x k)

variable (h : Remains f (insert i s) T)
include h

lemma eval_zero (x : ι → X) (j : ℕ) (r : R) (hr : r • f (b.u j) = 0) :
    r • b.eval i s T x j = 0 :=
  h _ _ fun k hk => b.at_zero _ _ _ hr k hk

lemma eval_linear (ki : k ≠ i) (x : ι → X) (j : ℕ) :
    ∃ D : X →ₗ[R] W, ∀ a, b.eval i s T (Function.update x k a) j = D a := by
  have hb : ∀ (r : R) (y : X), r • f (b.u j) = 0 → r • f y = 0 →
      r • T.toLinearMap (b.atAxis i s x j) k y = 0 := by
    intro r y hr hy
    apply h
    intro l hl
    by_cases e : l = k
    · subst l; simpa using hy
    simpa [e] using b.at_zero i x j hr l hl
  obtain ⟨D,d⟩ := b.linear j _ hb
  by_cases ks : k ∈ s
  · exact ⟨D,fun a => by rw [eval,b.at_other ki,if_pos ks];exact d a⟩
  exact ⟨T.toLinearMap (b.atAxis i s x j) k,fun a => by rw [eval,b.at_other ki,if_neg ks];rfl⟩

end Atlas
end
end CountableCorner
