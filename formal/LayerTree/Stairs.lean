import LayerTree.Slots
import LayerTree.Descent

/-! With one common rank-drop profile the binary tree of inspections
collapses to a single staircase, even across all arities up to k. -/
namespace LayerTree
open LayerPacking Submodule Function TwinFiltration.Tensor LayerCriterion
noncomputable section
universe w j v
variable {ι : Type j} [Fintype ι] {X : ι → Type v} [∀ i, AddCommGroup (X i)]
  [∀ i, Finite (X i)] {W : Type w} [AddCommGroup W] {p d e t m n : ℕ}
  {T : MultilinearMap ℤ X W} {U K : ∀ i, Submodule ℤ (X i)}
  {x y : ∀ i, X i} {S : Finset ι} {i : ι}

def stair (a : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | n+1 => stair a n + a (stair a n)

lemma stair_bound {a : ℕ → ℕ} {b : ℝ} (h : ∀ d, (a d : ℝ) ≤ b) (n : ℕ) :
    (stair a n:ℝ) ≤ n*b := by
  induction n with
  | zero => simp [stair]
  | succ n ih =>
    rw [stair];push_cast;linarith [h (stair a n)]

lemma stairs {A : Type*} [AddCommGroup A] [Finite A] (hp : p.Prime)
    (U : Submodule ℤ A) {a : ℕ → ℕ} {b : ℝ} (h : ∀ d, (a d:ℝ) ≤ b)
    (k : ℕ) :
    ∃ K ≤ U, (∀ n < k, depth p (stair a n) K ≤ release p (stair a n) U) ∧
      cod p K - cod p U ≤ ((k:ℝ)*(k-1)/2)*(b*dropP p U) := by
  induction k with
  | zero => exact ⟨U,le_rfl,by simp,by simp⟩
  | succ k ih =>
    obtain ⟨K,ku,g,b'⟩ := ih
    obtain ⟨J,ju,d,c⟩ := inspect hp U (stair a k)
    refine ⟨K ⊓ J,inf_le_left.trans ku,?_,?_⟩
    · intro n hn
      rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hn) with rfl|hn'
      · exact (depth_mono inf_le_right _).trans d
      exact (depth_mono inf_le_left _).trans (g _ hn')
    push_cast
    linarith [mul_le_mul_of_nonneg_right (stair_bound h k) (drop_nonneg (p:=p) U),
      cod_mod (p:=p) ku ju]

omit [Fintype ι] [∀ i, Finite (X i)] in
lemma one_route [DecidableEq ι] {a : ℕ → ℕ} {k : ℕ}
    (h : ∀ i d, Peaks p (release p d (U i)) {a d})
    (g : ∀ i, ∀ n < k, depth p (stair a n) (K i) ≤ release p (stair a n) (U i))
    (l : n+S.card ≤ k) : Route p U K S (stair a n) := by
  induction S using Finset.induction_on generalizing n with
  | empty => exact .nil _
  | @insert i S hi ih =>
    rw [Finset.card_insert_of_notMem hi] at l
    refine .cons hi _ (g i n (by omega)) (h i _) (ih (n:=n) (by omega)) ?_
    intro m hm
    rw [Finset.mem_singleton] at hm
    rw [hm,←stair]
    exact ih (by omega)

theorem common_profile (hp : p.Prime) (hX : ∀ i, Primary p (X i))
    {a : ℕ → ℕ} {b : ℝ} (h : ∀ i d, Peaks p (release p d (U i)) {a d})
    (hb : ∀ d, (a d:ℝ) ≤ b) {k : ℕ} (hk : Fintype.card ι ≤ k) :
    ∃ K : ∀ i, Submodule ℤ (X i), (∀ i, K i ≤ U i) ∧
      (∀ i, cod p (K i) - cod p (U i) ≤ ((k:ℝ)*(k-1)/2)*(b*dropP p (U i))) ∧
      ∀ {W : Type w} [AddCommGroup W] (T : MultilinearMap ℤ X W), Vanishes T U →
        T ∈ Slices W (fun i => (K i).mkQ) := by
  classical
  choose K ku g c using fun i => stairs hp (U i) hb k
  refine ⟨K,ku,c,?_⟩
  have r := one_route (S:=Finset.univ) h g (n:=0) (by simpa using hk)
  intro W _ T hz
  exact routed_slices hp hX r hz

end
end LayerTree
