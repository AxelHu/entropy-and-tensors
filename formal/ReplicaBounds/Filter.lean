import ReplicaBounds.Rank
import Mathlib.Algebra.Group.Subgroup.Basic

/-!
A pair of equality classes at each site enforces either collapse
or translation of the desired list on a connected binary chart.
The last lemma computes the surviving interference in a two-block test.
-/
namespace ReplicaBounds

variable {I R : Type*}

def select (m : I → Bit) (x : I → Bit) (i : I) := m i * x i

def respects (x u : R → I → Bit) :=
  ∀ i a b, x a i = x b i → u a i = u b i

theorem filter_shape (x u : R → I → Bit) (a : R) (ha : x a = 0)
    (h : respects x u) :
    ∃ m : I → Bit, ∀ b, u b = u a + select m (x b) := by
  classical
  let m (i : I) : Bit := if ∃ b, x b i = 1 ∧ u b i ≠ u a i then 1 else 0
  refine ⟨m,fun b => funext fun i => ?_⟩
  change u b i = u a i + m i * x b i
  rcases (by decide : ∀ z : Bit, z=0 ∨ z=1) (x b i) with e|e
  · rw [e,mul_zero,add_zero]
    exact h i b a (by rw [ha,e];rfl)
  · unfold m
    split
    · rename_i t
      obtain ⟨c,r,ne⟩ := t
      rw [h i b c (e.trans r.symm),e,mul_one]
      exact (by decide : ∀ r s : Bit, r ≠ s → r=s+1) _ _ ne
    · rename_i t
      rw [zero_mul, add_zero]
      by_contra ne; exact t ⟨b,e,ne⟩

theorem filter_connected (H : AddSubgroup (I → Bit))
    (x u : R → I → Bit) (a : R) (ha : x a = 0)
    (h : respects x u) (valid : ∀ b, u b ∈ H)
    (connected : ∀ m, (∀ b, select m (x b) ∈ H) →
      (∀ b, select m (x b) = 0) ∨ (∀ b, select m (x b) = x b)) :
    (∀ b, u b = u a) ∨ (∀ b, u b = u a + x b) := by
  obtain ⟨m,e⟩ := filter_shape x u a ha h
  have member (b) : select m (x b) ∈ H := by
    have v := H.sub_mem (valid b) (valid a)
    rwa [e b,add_sub_cancel_left] at v
  rcases connected m member with m0|m1
  · left; intro b; rw [e b,m0,add_zero]
  · right; intro b; rw [e b,m1]

theorem intensity (a b : ℤ) (ha : a=1 ∨ a= -1) (hb : b=1 ∨ b= -1)
    (ne : a ≠ b) :
    |1+a| ≠ |1+b| ∧ |1+1+1+a| ≠ |1+1+1+b| := by
  rcases ha with h|h <;> rcases hb with k|k <;> subst a <;> subst b <;>
    first | decide | contradiction

end ReplicaBounds
