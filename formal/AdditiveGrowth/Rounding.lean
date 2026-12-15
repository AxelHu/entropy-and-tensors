import AdditiveGrowth.Stable
import AdditiveGrowth.Lattice

/-! Bounds for a sum of independently rounded summands. -/

noncomputable section
namespace AdditiveGrowth
open Finset
open scoped Classical Pointwise

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {D : Type*} [Fintype D] {e : E ≃L[ℝ] (D → ℝ)} {r : ℝ} {N : ℕ}

lemma palette_bound {T : ℕ} {P U : Finset E}
    (hr : 0 < r) (hn : ‖e.toContinuousLinearMap‖ ≤ (N:ℝ))
    (hp : ∀ x ∈ P, x ∈ mesh e r) (hu : closeTo P U (T*r)) :
    #P ≤ #U * (2 * (N*T) + 1) ^ Fintype.card D := by
  let F (u : E) := palette e r u (N*T)
  have h : P ⊆ U.biUnion F := by
    intro x hx
    obtain ⟨u,hu',hd⟩ := hu x hx
    exact mem_biUnion.mpr ⟨u,hu',palette_mem hr hn (hp _ hx) hd⟩
  calc
    _ ≤ #(U.biUnion F) := card_le_card h
    _ ≤ ∑ u ∈ U, #(F u) := card_biUnion_le
    _ ≤ ∑ _ ∈ U, (2 * (N*T) + 1) ^ Fintype.card D :=
      sum_le_sum fun u _ => palette_size e r u _
    _ = _ := by simp

lemma round_sum {ι : Type*} (I : Finset ι) (A : ι → Finset E) (B : Finset E)
    (hr : 0 < r) (hn : ‖e.symm.toContinuousLinearMap‖ ≤ (N:ℝ)) :
    let P := B.image (roundTo e r) + ∑ i ∈ I, (A i).image (roundTo e r)
    (∀ x ∈ P, x ∈ mesh e r) ∧
    closeTo P ↑(B + ∑ i ∈ I, A i) (((#I:ℝ)+1) * ((N:ℝ)*r)) := by
  have first (S : Finset E) : ∀ x ∈ S.image (roundTo e r), x ∈ mesh e r := by
    intro x hx
    obtain ⟨y,_,rfl⟩ := mem_image.mp hx
    exact round_mem _
  have second (S : Finset E) : closeTo (S.image (roundTo e r)) S ((N:ℝ)*r) := by
    intro x hx
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hx
    exact ⟨_,hy,round_dist hr hn _⟩
  dsimp only
  induction I using Finset.induction_on with
  | empty =>
    simp only [sum_empty,add_zero,card_empty,Nat.cast_zero,zero_add,one_mul]
    exact ⟨first _,second _⟩
  | @insert i I hi ih =>
    rw [sum_insert hi,sum_insert hi,card_insert_of_notMem hi,Nat.cast_add,Nat.cast_one,
      add_comm ((A i).image _),add_comm (A i),← add_assoc (B.image _),← add_assoc B]
    constructor
    · intro x hx
      obtain ⟨a,ha,b,hb,rfl⟩ := mem_add.mp hx
      exact mesh_add (ih.1 a ha) (first _ b hb)
    · rw [add_mul _ 1,one_mul]
      exact ih.2.add (second _)

end AdditiveGrowth
