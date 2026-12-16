import ChannelFlags.Frozen

/-! The whole right-hand flag at the terminal time is already paid for at the initial time. -/
open Finset
namespace ChannelFlags
set_option maxHeartbeats 1200000

open Module
variable {K U V W : Type*} [Field K]
  [AddCommGroup U] [Module K U] [AddCommGroup V] [Module K V]
  [AddCommGroup W] [Module K W]
variable {I : Type*} {D : I → Type*} [∀ i, DivisionRing (D i)] [∀ i, Algebra K (D i)]
  {B : U →ₗ[K] V →ₗ[K] W}
variable {X : Flag K U} {Y : Flag K V} {a b : ℕ}

theorem Cheap.interval {X : Flag K U} {Y : Flag K V} (h : Cheap B X Y a b) (C : Atlas B D)
    (ab : a ≤ b) (hx : 0 < X.w b) :
    Y.w b ≤ cost B (X.atN a) (Y.atN a) := by
  by_cases py : 0 < Y.w b
  · obtain ⟨ha,hb⟩ := h.live C hx py (show a ≤ a from le_rfl) ab
    obtain ⟨x,tx,nx⟩ := (pos_iff (X.atN a)).mp ha
    obtain ⟨y,ty,ny⟩ := (pos_iff (Y.atN a)).mp hb
    obtain ⟨i,ux,vy⟩ := C.sees x y nx ny
    by_cases hf : (X.cut (C.u i)).w b = 0
    · have bill := h.prepaid C i hf hx py tx ux ab
      have small := Y.smaller (C.v i) (Y.mono ab ty) vy
      have recBound := Cheap.interval (h.cut_right C i tx ux) C ab hx
      have := Y.split (C.v i) b
      omega
    · have small := X.smaller (C.u i) (X.mono ab tx) ux
      have recBound := Cheap.interval (h.cut_left C i ty vy) C ab (Nat.pos_of_ne_zero hf)
      exact le_trans recBound (cost_mono B inf_le_left le_rfl)
  · omega
termination_by X.w b + Y.w b
decreasing_by all_goals omega

theorem interval_bound (C : Atlas B D)
    (X : ℕ → Submodule K U) (Y : ℕ → Submodule K V)
    (mx : Monotone X) (my : Monotone Y) (sx : ∀ n, finrank K (X n) = n)
    (sy : ∀ n, finrank K (Y n) = n) (ab : a ≤ b) (pb : 0 < b)
    (cheap : ∀ k : ℕ, a < k → k ≤ b → cost B (X k) (Y k) + 2 < 2*k) :
    b ≤ cost B (X a) (Y a) := by
  have e : Cheap B (fullFlag X mx sx) (fullFlag Y my sy) a b := by
    intro k h l
    change cost B (X k) (Y k) + 2 < finrank K (X k) + finrank K (Y k)
    rw [sx,sy,← two_mul]
    exact cheap k h l
  have px : 0 < (fullFlag X mx sx).w b := by
    change 0 < finrank K (X b)
    rwa [sx]
  exact (sy b).symm.le.trans (e.interval C ab px)
end ChannelFlags
