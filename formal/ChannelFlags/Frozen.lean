import ChannelFlags.Cheap

/-! Every view faithful on the left is frozen across a cheap interval. -/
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

theorem Cheap.frozen (h : Cheap B X Y a b) (C : Atlas B D) (i : I)
    (hf : (X.cut (C.u i)).w b = 0) (hx : 0 < X.w b) (hy : 0 < Y.w b)
    {k : ℕ} (ha : a ≤ k) (hb : k ≤ b) :
    (X.atN a).map (C.u i) * (Y.atN a).map (C.v i) =
    (X.atN k).map (C.u i) * (Y.atN k).map (C.v i) := by
  induction k, ha using Nat.le_induction with
  | base => rfl
  | succ n hn ih =>
    have en : n ≤ n+1 := Nat.le_succ _
    apply (ih (by omega)).trans
    by_contra e
    have jump := ProductFlags.vector_jump (Submodule.map_mono (f := C.u i) (X.mono en))
      (Submodule.map_mono (f := C.v i) (Y.mono en)) e
    rw [X.cut_zero _ hf (by omega)] at jump
    have sx : X.w (n+1) ≤ X.w n + 1 := X.step n
    have sy := Y.map_step (C.v i) n
    have pay := C.right_bill (X.atN (n+1)) (Y.atN (n+1)) i
    change _ + cost B (X.atN (n+1)) ((Y.cut (C.v i)).atN (n+1)) ≤ _ at pay
    have x₁ := (h.live C hx hy (show a ≤ n+1 by omega) hb).1
    have side := C.right_lower (X.atN (n+1)) ((Y.cut (C.v i)).atN (n+1)) x₁
    change (Y.cut (C.v i)).w (n+1) ≤ _ at side
    have low := h (n+1) (by omega) hb
    have := Y.split (C.v i) (n+1)
    omega

theorem Cheap.prepaid (h : Cheap B X Y a b) (C : Atlas B D) (i : I)
    (hf : (X.cut (C.u i)).w b = 0) (hx : 0 < X.w b) (hy : 0 < Y.w b)
    {x : U} (he : x ∈ X.atN a) (hne : C.u i x ≠ 0) (ab : a ≤ b) :
    finrank K ((Y.atN b).map (C.v i)) +
      cost B (X.atN a) ((Y.cut (C.v i)).atN a) ≤ cost B (X.atN a) (Y.atN a) := by
  have pay := C.right_bill (X.atN a) (Y.atN a) i
  rw [h.frozen C i hf hx hy ab le_rfl] at pay
  exact le_trans (Nat.add_le_add (C.right_view (X.atN b) (Y.atN b) i x
    (X.mono ab he) hne) le_rfl) pay
end ChannelFlags
