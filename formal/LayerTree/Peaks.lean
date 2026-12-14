import LayerTree.Plateau

/-! Spectra can be overestimates. For each relevant length a single
homogeneous branch suffices, regardless of multiplicity. -/
namespace LayerTree
open LayerPacking Submodule BiasCompression SlidingPencil
noncomputable section
variable {p n d e a b : ℕ} {X : Type*} [AddCommGroup X] [Finite X]

def Peaks (p : ℕ) (U : Submodule ℤ X) (s : Finset ℕ) : Prop :=
  ∀ n, grade p U (n+1) < grade p U n → n+1 ∈ s

variable {U H : Submodule ℤ X} {s : Finset ℕ}

lemma next_peak (h : Peaks p U s) {m : ℕ} (hk : depth p m U = ⊤)
    (hi : 0 < grade p U n) :
    ∃ j : ℕ, n+j+1 ∈ s ∧ grade p U n ≤ grade p U (n+j) := by
  induction r : m-n generalizing n with
  | zero =>
    have he : depth p n U = ⊤ := top_unique (hk ▸ depth_incr (p:=p) U (show m ≤ n by omega))
    rw [grade,he,dropP,cod_top] at hi
    linarith [cod_nonneg (p:=p) (depth p 1 (⊤ : Submodule ℤ X))]
  | succ k ih =>
    by_cases h' : grade p U (n+1) < grade p U n
    · exact ⟨0,h n h',le_rfl⟩
    obtain ⟨j,hj,c⟩ := ih (n:=n+1) (hi.trans_le (le_of_not_gt h')) (by omega)
    exact ⟨1+j,by rwa [←add_assoc],by rw [←add_assoc];exact (le_of_not_gt h').trans c⟩

lemma from_peaks (hp : p.Prime) (hX : Primary p X) (h : Peaks p U s)
    (hu : U ≤ H) (cover : ∀ l ∈ s, ∀ y ∈ depth p l U, p^(l-e) • y ∈ H) :
    depth p e U ≤ H := by
  obtain ⟨m,hm⟩ := integral_cod hp hX U
  have hk : depth p m U = ⊤ := top_depth_lt hp hX U (by linarith)
  suffices ∀ i ≤ e, depth p i U ≤ H from this _ le_rfl
  intro i he
  induction i with
  | zero => simpa using hu
  | succ n ih =>
    have ih₀ := ih (by omega)
    by_cases h₀ : 0 < grade p U n
    · obtain ⟨j,hj,c⟩ := next_peak h hk h₀
      rw [←plateau hp U c]
      refine sup_le ih₀ ?_
      rintro _ ⟨y,hy,rfl⟩
      have h₁ := cover _ hj y hy
      have h₂ : n+j+1-e ≤ j := by omega
      change p^j • y ∈ H
      obtain ⟨r,hr⟩ := Nat.exists_eq_add_of_le' h₂
      have h₃ := H.nsmul_mem h₁ (p^r)
      rwa [←mul_smul,←pow_add,←hr] at h₃
    rw [grade_eq] at h₀
    rw [←same_cod hp (depth_incr (p:=p) U (Nat.le_succ n)) (by linarith)]
    exact ih₀

end
end LayerTree
