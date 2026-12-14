import BlockDescent.Mass
import BlockDescent.Separate

/-! A successful array and its transpose saturate both sides of a cut. -/
namespace BlockDescent
open Submodule Function Finset
noncomputable section
variable {H A C : Type*} [AddCommGroup H] [AddCommGroup A] [AddCommGroup C]
    {n k p q : ℕ}

variable {F : Probe H A C} {w : Fin k → Fin n → H} {S : Submodule ℤ A}
    {T : Submodule ℤ (Account C)}

lemma sends (F : Probe H A C) (w : Fin k → Fin n → H) (S : Submodule ℤ A) :
    (block S n).map (act F w) ≤ block (reach F S) k := by
  rintro _ ⟨x,hx,rfl⟩
  refine (block_iff _).mpr (fun j => ?_)
  rw [act_apply]
  exact Submodule.sum_mem _ fun i _ => reach_mem F (w j i) ((block_iff x).mp hx i)

lemma contains_kernel (h : Hits (paired F) S T w) :
    (act F w).ker ≤ block S n := by
  intro x hx
  refine (block_iff x).mpr (h x (fun j y _ => ?_))
  simp only [paired_val,←map_sum]
  have e := congrFun (LinearMap.mem_ker.mp hx) j
  rw [act_apply] at e
  rw [e,Pi.zero_apply,map_zero]

lemma annihilates (z : ZeroOn (paired F) S T) (y : Account C) (hy : y ∈ T) :
    reach F S ≤ y.ker := reach_le fun h x hx => z h x hx y hy

lemma all_at (f : (Fin k → C) →ₗ[ℤ] Cash C)
    (h : (block S n).map (act F w) ≤ f.ker)
    (hit : Hits (swap (paired F)) T S (flip w)) : ∀ j, probe_at f j ∈ T := by
  refine hit (probe_at f) (fun i x hx => ?_)
  have e : f (act F w (Pi.single i x)) = 0 := h ⟨_,in_block i hx,rfl⟩
  rw [eval_sum] at e
  refine Eq.trans (Finset.sum_congr rfl ?_) e
  intro j _
  change probe_at f j (F (w j i) x) = probe_at f j (act F w (Pi.single i x) j)
  rw [act_apply,sum_eq_single i]
  · simp
  · intro v _ hv
    simp [Pi.single_eq_of_ne hv]
  · simp

theorem saturates [Finite C] (z : ZeroOn (paired F) S T)
    (hit : Hits (swap (paired F)) T S (flip w)) :
    (block S n).map (act F w) = block (reach F S) k := by
  refine le_antisymm (sends _ _ _) (fun x hx => separate_power _ _ ?_)
  intro f hf
  rw [eval_sum]
  exact Finset.sum_eq_zero fun j _ =>
    annihilates z _ (all_at f hf hit j) ((block_iff x).mp hx j)

end
end BlockDescent
