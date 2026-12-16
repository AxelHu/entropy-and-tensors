import ProductFlags.Results
import ChannelFlags.Interval

/-! Replace each cheap stretch by its initial price. -/
open Finset
namespace ChannelFlags
set_option maxHeartbeats 1200000

open ProductFlags

structure Regular (d : ℕ → ℕ) : Prop where
  mono : Monotone d
  prepaid {a b : ℕ} : a ≤ b → (∀ k : ℕ, a < k → k ≤ b → d k < 2*k) → b+1 ≤ d a

def floorCost (d : ℕ → ℕ) : ℕ → ℕ
  | 0 => d 0
  | k+1 => if 2*(k+1) ≤ d (k+1) then d (k+1) else floorCost d k

theorem witness (d : ℕ → ℕ) (n : ℕ) :
    ∃ a ≤ n, floorCost d n = d a ∧ ∀ k : ℕ, a < k → k ≤ n → d k < 2*k := by
  induction n with
  | zero => exact ⟨0,le_rfl,rfl,by intros; omega⟩
  | succ n ih =>
    rcases le_or_gt (2*(n+1)) (d (n+1)) with e|e
    · exact ⟨n+1,le_rfl,by rw [floorCost,if_pos e],by intros; omega⟩
    obtain ⟨a,ha,eq,cheap⟩ := ih
    refine ⟨a,by omega,by rw [floorCost,if_neg (not_le.mpr e),eq],?_⟩
    intro k h l
    by_cases hi : k = n+1
    · rwa [hi]
    exact cheap k h (by omega)

theorem Regular.lower {d : ℕ → ℕ} (h : Regular d) (n : ℕ) : floorCost d n ≤ d n := by
  obtain ⟨a,ha,eq,_⟩ := witness d n
  rw [eq]
  exact h.mono ha

theorem Regular.schedule {d : ℕ → ℕ} (h : Regular d) : Schedule (floorCost d) := by
  constructor
  · intro n
    obtain ⟨a,ha,eq,lo⟩ := witness d n
    rw [eq]
    exact h.prepaid ha lo
  · intro n e
    rw [floorCost] at e ⊢
    split
    · assumption
    · simp_all

open Module
variable {K U V W : Type*} [Field K]
  [AddCommGroup U] [Module K U] [AddCommGroup V] [Module K V]
  [AddCommGroup W] [Module K W]
variable {I : Type*} {D : I → Type*} [∀ i, DivisionRing (D i)] [∀ i, Algebra K (D i)]
  {B : U →ₗ[K] V →ₗ[K] W}

theorem regular (C : Atlas B D)
    (X : ℕ → Submodule K U) (Y : ℕ → Submodule K V)
    (mx : Monotone X) (my : Monotone Y) (sx : ∀ n, finrank K (X n) = n)
    (sy : ∀ n, finrank K (Y n) = n) :
    Regular (fun n => cost B (X (n+1)) (Y (n+1))) := by
  constructor
  · intro a b h
    haveI : FiniteDimensional K (X (b+1)) := (fullFlag X mx sx).fin (b+1)
    haveI : FiniteDimensional K (Y (b+1)) := (fullFlag Y my sy).fin (b+1)
    exact cost_mono B (mx (Nat.succ_le_succ h)) (my (Nat.succ_le_succ h))
  · intro a b h low
    apply interval_bound C X Y mx my sx sy (Nat.succ_le_succ h) (by omega)
    intro k l r
    have p := low (k-1) (by omega) (by omega)
    rw [show k-1+1 = k by omega] at p
    omega
end ChannelFlags
