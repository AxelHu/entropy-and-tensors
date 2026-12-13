import GuardedDuality.Functionals
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Fintype.BigOperators

/-!
# Finite laws and projection masses

The sample space is the finite support, so its atom weights are
positive. The observable alphabet need not have a decidable equality.
Natural logarithms are used until normalization.
-/
namespace GuardedDuality
noncomputable section
open scoped Classical

variable {Ω α B : Type*}

structure Law (Ω : Type*) [Fintype Ω] where
  p : Ω → ℝ
  pos : ∀ x, 0 < p x
  total : ∑ x, p x = 1

def matchOn (f : α → Ω → B) (S : Set α) (x y : Ω) : Prop := ∀ i ∈ S, f i x = f i y

namespace matchOn
variable {f : α → Ω → B} {S T : Set α} {x y z : Ω}

lemma refl (f : α → Ω → B) (S : Set α) (x : Ω) : matchOn f S x x := fun _ _ => rfl

lemma symm (e : matchOn f S x y) : matchOn f S y x := fun i hi => (e i hi).symm

lemma trans (e : matchOn f S x y) (g : matchOn f S y z) : matchOn f S x z :=
  fun i hi => (e i hi).trans (g i hi)

lemma mono (e : matchOn f S x y) (h : T ⊆ S) : matchOn f T x y := fun i hi => e i (h hi)

lemma union (e : matchOn f S x y) (g : matchOn f T x y) : matchOn f (S ∪ T) x y :=
  fun i hi => hi.elim (e i) (g i)
end matchOn

namespace Law
variable [Fintype Ω] (u : Law Ω) (f : α → Ω → B)
variable {S T : Set α} {x y : Ω}

def mass (S : Set α) (x : Ω) : ℝ := ∑ y, if matchOn f S x y then u.p y else 0

def H (S : Set α) : ℝ := ∑ x, u.p x * (- Real.log (u.mass f S x))

lemma live (S : Set α) (x : Ω) : 0 < u.mass f S x := by
  unfold mass
  apply Finset.sum_pos'
  · intro y _
    split
    · exact (u.pos _).le
    · exact le_rfl
  · exact ⟨x,Finset.mem_univ _,by simpa [matchOn.refl] using u.pos x⟩

lemma invariant (e : matchOn f S x y) : u.mass f S x = u.mass f S y := by
  apply Finset.sum_congr rfl
  intro z _
  rw [show matchOn f S x z = matchOn f S y z from
    propext ⟨e.symm.trans, e.trans⟩]

lemma smaller (h : S ⊆ T) (x : Ω) : u.mass f T x ≤ u.mass f S x := by
  apply Finset.sum_le_sum
  intro y _
  by_cases p : matchOn f T x y
  · rw [if_pos p,if_pos (p.mono h)]
  · rw [if_neg p]
    split
    · exact (u.pos _).le
    · exact le_rfl

@[simp] lemma H_empty : u.H f ∅ = 0 := by simp [H,mass,matchOn,u.total]

lemma increasing : Monotone (u.H f) := by
  intro S T h
  exact Finset.sum_le_sum (fun x _ => mul_le_mul_of_nonneg_left
    (neg_le_neg (Real.log_le_log (u.live f T x) (u.smaller f h x))) (u.pos _).le)

/-- A bipartite projection fiber is a full cell of the joint
partition when it is nonempty. Its normalized mass is then one. -/
def cell (S T : Set α) (y z : Ω) : ℝ :=
  ∑ x, if matchOn f S x y ∧ matchOn f T x z then u.p x / u.mass f (S ∪ T) x else 0

theorem cell_bound (S T : Set α) (y z : Ω) :
    u.cell f S T y z ≤ if matchOn f (S ∩ T) y z then 1 else 0 := by
  by_cases h : ∃ a, matchOn f S a y ∧ matchOn f T a z
  · obtain ⟨a,h1,h2⟩ := h
    have ht : matchOn f (S ∩ T) y z :=
      (h1.symm.mono Set.inter_subset_left).trans (h2.mono Set.inter_subset_right)
    rw [if_pos ht]
    suffices u.cell f S T y z = u.mass f (S ∪ T) a / u.mass f (S ∪ T) a by
      rw [this,div_self (u.live _ _ _).ne']
    conv_rhs => lhs; unfold mass
    rw [div_eq_mul_inv,Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro x _
    have p : matchOn f S x y ∧ matchOn f T x z ↔ matchOn f (S ∪ T) a x := by
      constructor
      · rintro ⟨l,r⟩
        exact (h1.trans l.symm).union (h2.trans r.symm)
      · intro g
        exact ⟨(g.symm.mono Set.subset_union_left).trans h1,
          (g.symm.mono Set.subset_union_right).trans h2⟩
    rw [if_congr p rfl rfl]
    split
    · rename_i g
      rw [u.invariant f g,div_eq_mul_inv]
    · simp
  · have z0 : u.cell f S T y z = 0 :=
      Finset.sum_eq_zero (fun x _ => if_neg (fun k => h ⟨x,k⟩))
    rw [z0]
    split <;> simp

end Law
end
end GuardedDuality
