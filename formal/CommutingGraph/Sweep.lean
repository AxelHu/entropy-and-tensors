import CommutingGraph.Sections

/-! Averaging and disintegration at a pair of nonadjacent vertices. -/
noncomputable section
namespace CommutingGraph
open Subgroup Finset
open scoped Classical BigOperators

variable {H : Type*} [Group H]

open scoped commutatorElement
variable {V : Type*} [DecidableEq V]

def sweep (f : V → H) (i j : V) (x y : H) := put (put f i x) j y

variable {N J : Subgroup H} {E F : Finset (V × V)} {f : V → H} {i j : V} {x y : H}

omit [Group H] in
lemma sweep_left (h : i ≠ j) : sweep f i j x y i = x := by
  rw [sweep,put_ne _ h,put_eq]

omit [Group H] in
@[simp] lemma sweep_right : sweep f i j x y j = y := put_eq _ _ _

omit [DecidableEq V] in
lemma rev_nonadj (h : ¬adj E i j) : ¬adj E j i := fun h' => h h'.symm

lemma sweep_valid (h : stable J N) (hij : i ≠ j) (he : ¬adj E i j) (hf : ¬adj F i j) :
    valid J N E F (sweep f i j x y) ↔
      valid J N E F (sweep f i j 1 1) ∧ x ∈ choices h E F f i ∧ y ∈ choices h E F f j := by
  unfold sweep
  rw [valid_put,accepts_put (rev_nonadj he) (rev_nonadj hf),put_comm f hij x 1,valid_put,
    accepts_put he hf,put_comm f hij 1 1,and_assoc]
  rfl

variable [Fintype H] [Fintype V]

lemma put_mean (g : (V → H) → ℝ) (i : V) :
    (𝔼 f, 𝔼 x, g (put f i x)) = 𝔼 f, g f := by
  have hm (f : V → H) : (𝔼 x, g (f * put 1 i x)) = 𝔼 x, g (put f i x) := by
    apply Fintype.expect_equiv (Equiv.mulLeft (f i))
    intro x
    apply congrArg g
    funext k
    by_cases hk : k = i <;> simp [put,hk]
  have hn (x : H) : (𝔼 f : V → H, g (f * put 1 i x)) = 𝔼 f, g f :=
    Fintype.expect_equiv (Equiv.mulRight (put 1 i x)) _ _ (fun _ => rfl)
  simp only [← hm]
  rw [Finset.expect_comm]
  simp only [hn,Finset.expect_const Finset.univ_nonempty]

lemma sweep_mean (g : (V → H) → ℝ) (i j : V) :
    (𝔼 f, 𝔼 x, 𝔼 y, g (sweep f i j x y)) = 𝔼 f, g f :=
  (put_mean (fun f => 𝔼 y, g (put f j y)) i).trans (put_mean g j)

end CommutingGraph
