import GuardedDuality.Lift
import GuardedDuality.Coding

/-! # A system of simultaneous guarded tests

The input here is raw finite data together with a family of conditional
encodings. The digits of *different* tests need not be independent.
All auxiliary masks and guards are constructed in this module.
-/
namespace GuardedDuality.Channel
open scoped Classical
noncomputable section

structure Panel (M I Ω K : Type) [Field K] where
  see : M → Setoid Ω
  tag : I → Setoid Ω
  must : I → Finset M
  can : I → Set M
  apart : ∀ i m, m ∈ must i → m ∉ can i
  len : I → ℕ
  digits : I → Ω → ℕ → K
  slope : Option I ↪ K
  move : ∀ i j, j < len i →
    Shift (fun x y => tag i x y ∧ ∀ m ∈ must i, see m x y) (digits i) j
  know : ∀ i m, m ∈ can i → ∀ j, j < len i →
    Known (fun x y => (tag i x y ∧ ∀ a ∈ must i, see a x y) ∧ see m x y) (digits i) j

namespace Panel
variable {M I Ω K : Type} [Field K] (a : Panel M I Ω K)

inductive Role (a : Panel M I Ω K) where
  | data (m : M)
  | label (i : I)
  | axis (b : Option I)
  | unlock (i : I)
  | guard (i : I)
  | plain (i : I) (j : Fin (a.len i))
  | twist (i : I) (j : Fin (a.len i))
  deriving Fintype

open Role

abbrev Cash (M I Ω K : Type) := Coins Ω I (I × Option M) K
abbrev State (M I Ω K : Type) := K × Cash M I Ω K

def keys (i : I) : Finset (I × Option M) :=
  insert (i,none) ((a.must i).image (fun m => (i,some m)))

def addenda (m : M) (x : State M I Ω K) (i : I) : K :=
  if m ∈ a.must i then x.2.2.2.2 (i,some m)
  else if m ∈ a.can i then 0 else x.2.2.2.1 i

def axisValue (b : Option I) (x : State M I Ω K) := x.2.2.1 + a.slope b * x.1
def shield (i : I) (x : State M I Ω K) := x.1 + x.2.2.2.1 i
def segment (i : I) (k : ℕ) (x : State M I Ω K) : Fin k → K :=
  fun j => a.digits i x.2.1 j.val
def encrypted (i : I) (j : ℕ) (x : State M I Ω K) :=
  x.1 + (∑ b ∈ a.keys i, x.2.2.2.2 b) + a.digits i x.2.1 j

@[implicit_reducible] def offer : Shares a.Role K (Cash M I Ω K)
  | data m =>
      Setoid.comap (fun x => x.2.1) (a.see m) ⊓ Setoid.ker (a.addenda m)
  | label i =>
      Setoid.comap (fun x => x.2.1) (a.tag i) ⊓
        Setoid.ker (fun x => x.2.2.2.2 (i,none)) ⊓ Setoid.ker (a.axisValue (some i))
  | axis b => Setoid.ker (a.axisValue b)
  | unlock i => Setoid.ker (fun x => x.2.2.2.1 i)
  | Role.guard i => Setoid.ker (shield i)
  | plain i j => Setoid.ker (a.axisValue (some i)) ⊓ Setoid.ker (a.segment i (j.val+1))
  | twist i j => Setoid.ker (a.axisValue (some i)) ⊓ Setoid.ker (shield i) ⊓
      Setoid.ker (a.segment i j.val) ⊓ Setoid.ker (a.encrypted i j.val)

variable [Fintype I]

def cost (raw : M → ℕ) (aux : I → ℕ) : a.Role → ℕ
  | data m => raw m + Fintype.card I
  | label i => aux i + 1 + 1
  | plain _ j => j.val + 1 + 1
  | twist _ j => j.val + 1 + 2
  | _ => 1

lemma affordable [Fintype K] {raw : M → ℕ} {aux : I → ℕ}
    (pay : ∀ m, Pay (Fintype.card K) (raw m) (a.see m))
    (labels : ∀ i, Pay (Fintype.card K) (aux i) (a.tag i)) (x : a.Role) :
    Pay (Fintype.card K) (a.cost raw aux x) (a.offer x) := by
  cases x with
  | data m =>
    exact ((pay m).pull _).add (paid (a.addenda m) (k := Fintype.card I) (by simp))
  | label i =>
    exact (((labels i).pull _).add (scalar _)).add (scalar _)
  | axis i => exact scalar _
  | unlock i => exact scalar _
  | guard i => exact scalar _
  | plain i j =>
    rw [cost,Nat.add_comm (j.val+1)]
    exact (scalar _).add (word _)
  | twist i j =>
    rw [cost,show j.val+1+2 = 1+1+j.val+1 by omega]
    exact (((scalar _).add (scalar _)).add (word _)).add (scalar _)

end Panel
end
end GuardedDuality.Channel
