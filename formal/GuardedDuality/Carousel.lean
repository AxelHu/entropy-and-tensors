import GuardedDuality.Selector
import Mathlib.Data.ZMod.Basic

/-! # A cyclic realization with exactly 2C-1 selectors -/
namespace GuardedDuality.Channel.Chart
open scoped Classical
noncomputable section

variable {α : Type} {C : ℕ}

def carousel (p : α → ℕ) (pos : ∀ i, 1 ≤ p i) (cap : ∀ i, p i ≤ C) (one : 1 ≤ C) :
    Chart α (ZMod (2*C-1)) C := by
  letI : NeZero (2*C-1) := ⟨by omega⟩
  let span (j : Fin (C-1)) : ZMod (2*C-1) := ↑(j.val + 1)
  have val (i : Fin (C-1)) : (span i).val = i.val+1 := by
    dsimp only [span]
    rw [ZMod.val_natCast,Nat.mod_eq_of_lt (by omega)]
  have inj : Function.Injective span := by
    intro i j h
    have w := congrArg ZMod.val h
    rw [val,val] at w
    exact Fin.ext (by omega)
  refine ⟨p,pos,cap,one,fun x j => x - span j, fun x _ _ h => inj (sub_right_injective h),
    ?_,?_,span,inj⟩
  · intro i j h
    have z := sub_eq_self.mp h
    have t := val j
    rw [z,ZMod.val_zero] at t
    omega
  · intro i j t h
    change i - span j - span t = i at h
    rw [sub_sub] at h
    have z : ((↑(j.val+1 + (t.val+1)) : ZMod (2*C-1))) = 0 := by
      rw [Nat.cast_add]
      exact sub_eq_self.mp h
    have u := congrArg ZMod.val z
    rw [ZMod.val_natCast,ZMod.val_zero,Nat.mod_eq_of_lt (by omega)] at u
    omega

end
end GuardedDuality.Channel.Chart
