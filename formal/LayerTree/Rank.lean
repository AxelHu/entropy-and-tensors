import LayerTree.Transfer

/-! The quadratic bound needs the rank of the observations only,
not the rank or exponent of any ambient group. -/
namespace LayerTree
open LayerPacking Submodule Function TwinFiltration.Tensor LayerCriterion
noncomputable section
universe w j v
variable {ι : Type j} [Fintype ι] {X : ι → Type v} [∀ i, AddCommGroup (X i)]
  [∀ i, Finite (X i)] {W : Type w} [AddCommGroup W] {p d e t m n : ℕ}
  {T : MultilinearMap ℤ X W} {U K : ∀ i, Submodule ℤ (X i)}
  {x y : ∀ i, X i} {S : Finset ι} {i : ι}

open Finset

theorem rank_policy (hp : p.Prime) (hX : ∀ i, Primary p (X i)) {b : ι → ℝ}
    (bound : ∀ i, cod p (U i) ≤ b i) (q : ∀ i, (d:ℝ)*dropP p (U i) ≤ n*b i)
    (cl : ClosedAt p d U) (hm : (∑ i, dropP p (U i)) ≤ m) :
    ∃ K : ∀ i, Submodule ℤ (X i), (∀ i, K i ≤ U i) ∧
      (∀ i, cod p (K i) - cod p (U i) ≤ (tri (n+m)-tri n)*b i) ∧
      Policy.{w} p U K univ d := by
  classical
  induction m using Nat.strong_induction_on generalizing U n d with
  | h m ih =>
    rcases shortest hp hX U with h|⟨i,r,s,g⟩
    · refine ⟨U,fun _ => le_rfl,?_,Policy.finished h d⟩
      intro j
      rw [sub_self]
      exact mul_nonneg (sub_nonneg.mpr (tri_inc _ _)) ((cod_nonneg _).trans (bound j))
    let V := advance p d (r+1) U i
    have uv (j) : U j ≤ V j := advance_le _ _ _ _ _ _
    have c : (∑ j, dropP p (V j)) + 1 ≤ m := (shrinks g d).trans hm
    have t : (1:ℝ) ≤ m := by
      have k : 0 ≤ ∑ j, dropP p (V j) := sum_nonneg (fun j _ => drop_nonneg _)
      linarith
    have mt : 1 ≤ m := by exact_mod_cast t
    have mb : (∑ j, dropP p (V j)) ≤ ((m-1:ℕ):ℝ) := by
      rw [Nat.cast_sub mt,Nat.cast_one];linarith
    obtain ⟨J,jv,cj,tail⟩ := ih (m-1) (by omega)
      (fun j => (cod_anti (uv j)).trans (bound j))
      (fun j => charged s i j (q j) (bound j)) (cl.advance i (r+1)) mb
    choose I iu cut cost using fun j => inspect hp (U j) d
    let K := fun j => I j ⊓ J j
    refine ⟨K,fun j => inf_le_left.trans (iu j),?_,
      Policy.transfer hp hX cl s (fun j => (depth_mono inf_le_left _).trans (cut j))
        (fun _ => inf_le_right) tail⟩
    intro j
    have w := cj j
    rw [show n+1+(m-1)=n+m by omega,tri_next] at w
    unfold K
    linarith [cod_mod (p:=p) ((iu j).trans (uv j)) (jv j),cost j,q j]

theorem rank_bound (hp : p.Prime) (hX : ∀ i, Primary p (X i))
    (U : ∀ i, Submodule ℤ (X i)) (hm : (∑ i, dropP p (U i)) ≤ m) :
    ∃ K : ∀ i, Submodule ℤ (X i), (∀ i, K i ≤ U i) ∧
      (∀ i, cod p (K i) ≤ (1+tri m)*cod p (U i)) ∧
      ∀ {W : Type w} [AddCommGroup W] (T : MultilinearMap ℤ X W), Vanishes T U →
        T ∈ Slices W (fun i => (K i).mkQ) := by
  have cl : ClosedAt p 0 U := fun j => by simp
  obtain ⟨K,ku,c,r⟩ := rank_policy.{w} hp hX (fun _ => le_rfl) (n:=0) (by simp) cl hm
  refine ⟨K,ku,?_,?_⟩
  · intro j
    have u := c j
    rw [zero_add,show tri 0 = 0 by simp [tri]] at u
    linarith
  intro W _ T hz
  exact Policy.decompose hp hX r hz

#print axioms rank_bound

end
end LayerTree
