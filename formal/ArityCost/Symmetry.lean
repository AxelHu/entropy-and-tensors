import ArityCost.Package

/-! The scalar obstruction is invariant under all slot permutations. -/
namespace ArityCost
open Finset Function LocalDecoder
noncomputable section
variable {p a b t L m n M : ℕ} {ι σ : Type} [Fintype ι] [Fintype σ] [DecidableEq ι] [DecidableEq σ]

lemma relabel (I : Finset ι) (e : σ ≃ σ) (q q' : σ → ι → ℤ)
    (a : ∀ s, q s = q' (e s)) : value I q = value I q' := by
  unfold value
  refine Fintype.sum_equiv (e.arrowCongr (Equiv.refl ι)) _ _ fun w => ?_
  congr 1
  · unfold mask
    refine prod_congr rfl fun j _ => ?_
    congr 1
    unfold count
    exact Fintype.sum_equiv e _ _ fun s => by simp [Equiv.arrowCongr_apply]
  exact Fintype.prod_equiv e _ _ fun s => by simp [Equiv.arrowCongr_apply,a]

namespace Scale
variable (h : Scale n m b) [NeZero p]

theorem symmetric (e : Slots m ≃ Slots m) (x : Slots m → h.space p) :
    h.joint p (x ∘ e) = h.joint p x := by
  rw [h.eval_joint,h.eval_joint]
  refine sum_congr rfl fun i _ => congrArg (grow p (below b m i)) ?_
  apply sum_bijective e.finsetCongr e.finsetCongr.bijective
  · intro S; simp [allSets]
  intro S _
  rw [diag,diag,MultilinearMap.sum_apply,MultilinearMap.sum_apply]
  refine sum_congr rfl fun r _ => ?_
  change (value (marked i) (fun s => (h.choosePort p i S r s).read ((x ∘ e) s)) :
    Cyc p (level b m i)) =
    (value (marked i) (fun s => (h.choosePort p i (e.finsetCongr S) r s).read (x s)) :
    Cyc p (level b m i))
  congr 1
  apply relabel _ e
  intro s
  simp [choosePort]

end Scale

end
end ArityCost
