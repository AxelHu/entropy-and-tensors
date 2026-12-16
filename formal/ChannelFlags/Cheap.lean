import ChannelFlags.Flags
import ChannelFlags.Budget

/-! A two-unit saving cannot persist across the birth of either side. -/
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

def Cheap (B : U →ₗ[K] V →ₗ[K] W) (X : Flag K U) (Y : Flag K V) (a b : ℕ) :=
  ∀ k : ℕ, a < k → k ≤ b → cost B (X.atN k) (Y.atN k) + 2 < X.w k + Y.w k

theorem Cheap.live (h : Cheap B X Y a b) (C : Atlas B D)
    (x : 0 < X.w b) (y : 0 < Y.w b) {k : ℕ} (ea : a ≤ k) (eb : k ≤ b) :
    0 < X.w k ∧ 0 < Y.w k := by
  induction eb using Nat.decreasingInduction with
  | self => exact ⟨x,y⟩
  | of_succ n en ih =>
    obtain ⟨xp,yp⟩ := ih (by omega)
    have hx := C.left_lower (X.atN (n+1)) (Y.atN (n+1)) yp
    have hy := C.right_lower (X.atN (n+1)) (Y.atN (n+1)) xp
    have h₀ := h (n+1) (by omega) en
    have sx : X.w (n+1) ≤ X.w n + 1 := X.step n
    have sy : Y.w (n+1) ≤ Y.w n + 1 := Y.step n
    change X.w (n+1) ≤ cost B (X.atN (n+1)) (Y.atN (n+1)) at hx
    change Y.w (n+1) ≤ cost B (X.atN (n+1)) (Y.atN (n+1)) at hy
    omega

theorem Cheap.cut_left (h : Cheap B X Y a b) (C : Atlas B D) (i : I)
    {y : V} (hy : y ∈ Y.atN a) (ne : C.v i y ≠ 0) :
    Cheap B (X.cut (C.u i)) Y a b := by
  intro k ea eb
  have e₀ := C.left_bill (X.atN k) (Y.atN k) i y (Y.mono ea.le hy) ne
  change _ + cost B ((X.cut (C.u i)).atN k) (Y.atN k) ≤ _ at e₀
  have e₁ := X.split (C.u i) k
  have e₂ := h k ea eb
  omega

theorem Cheap.cut_right (h : Cheap B X Y a b) (C : Atlas B D) (i : I)
    {x : U} (hx : x ∈ X.atN a) (ne : C.u i x ≠ 0) :
    Cheap B X (Y.cut (C.v i)) a b := by
  intro k ea eb
  have e₀ := C.right_bill (X.atN k) (Y.atN k) i
  change _ + cost B (X.atN k) ((Y.cut (C.v i)).atN k) ≤ _ at e₀
  have e₁ := Y.split (C.v i) k
  have e₂ := h k ea eb
  have e₃ := C.right_view (X.atN k) (Y.atN k) i x (X.mono ea.le hx) ne
  omega
end ChannelFlags
