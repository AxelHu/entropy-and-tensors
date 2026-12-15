import WeakEmbeddings.Cluster
import WeakEmbeddings.Segment
import AffineEmbeddings.Support
import AffineEmbeddings.Oscillation
import AffineEmbeddings.Bits

/-! Fixed data of the equal-ratio binary reduction. The normalization scale remains free. -/

noncomputable section
namespace WeakEmbeddings
open Finset
open scoped Classical

open AffineEmbeddings

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
variable {A : Type*}

structure World (E F A : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] where
  φ : Bool → Sim E
  X : Set E
  src : Attr φ X
  dimE : FiniteDimensional ℝ E
  z : E
  hz : z ∈ X
  α : ℝ
  ratio : ∀ i, (φ i).r = α
  ψ : A → Sim F
  Y : Set F
  dst : Attr ψ Y
  b : ℝ
  M : ℝ
  ab : α < b
  Mlt : M < 1
  lo : ∀ i, b ≤ (ψ i).r
  up : ∀ i, (ψ i).r ≤ M
  clusters : Clusters ψ Y
  noSegment : NoSegment Y
  D : ℝ
  D1 : 1 ≤ D
  dx : ∀ x ∈ X, ∀ y ∈ X, dist x y ≤ D
  dy : ∀ x ∈ Y, ∀ y ∈ Y, dist x y ≤ D
  κ : ℝ
  kp : 0 < κ

namespace World
variable (m : World E F A)

lemma ap : 0 < m.α := by rw [← m.ratio true]; exact (m.φ true).pos
lemma alt : m.α < 1 := by rw [← m.ratio true]; exact m.src.lt true
lemma bp : 0 < m.b := m.ap.trans m.ab
lemma ble : m.b ≤ m.M := by
  obtain ⟨a⟩ := m.dst.letters
  exact (m.lo a).trans (m.up a)
lemma blt : m.b < 1 := m.ble.trans_lt m.Mlt
lemma mp : 0 < m.M := m.bp.trans_le m.ble
lemma dp : 0 < m.D := zero_lt_one.trans_le m.D1
lemma apow (n : ℕ) : 0 < m.α^n := pow_pos m.ap n

lemma pow_antitone : Antitone (fun n : ℕ => m.α^n) :=
  pow_right_anti₀ m.ap.le m.alt.le

lemma word_ratio (u : List Bool) : (word m.φ u).r = m.α^u.length :=
  word_homogeneous m.φ m.ratio u

def NoReturn : Prop :=
  ∀ n : ℕ, 0 < n → ∀ v : List A, m.α^n ≠ (word m.ψ v).r


lemma ale (n : ℕ) : m.α^n ≤ 1 := pow_le_one₀ m.ap.le m.alt.le

def reachRadius := 16*m.D/(m.b*m.b)

def margin (l : ℕ) := 2*m.D*m.α^l/m.b

lemma radius_pos : 0 < m.reachRadius :=
  div_pos (mul_pos (by norm_num) m.dp) (mul_pos m.bp m.bp)

lemma margin_pos (l : ℕ) : 0 < m.margin l :=
  div_pos (mul_pos (mul_pos (by norm_num) m.dp) (m.apow _)) m.bp

def Anchor (f : Emb E F) : F := ev f m.z

structure Bounds (r : ℝ) (f : Emb E F) : Prop where
  upper : ∀ x : E, ‖f.1 x‖ ≤ r*‖x‖
  lower : m.κ*r ≤ sizeOn m.X f

structure Band (θ ρ : ℝ) (b : ℝ) : Prop where
  positive : 0 < θ
  small : θ ≤ 1
  lo : θ ≤ ρ
  hi : ρ ≤ θ/b

def Hits (f : Emb E F) (W : ℕ) : Prop :=
  ∀ u : List Bool, u.length = W → ∃ x ∈ m.X, ev f ((word m.φ u).act x) ∈ m.Y

structure Packet (θ : ℝ) (n W B : ℕ) where
  many : 0 < B
  scale : ℝ
  band : Band θ scale m.b
  map : Fin B → Emb E F
  bounds : ∀ a, m.Bounds scale (map a)
  hits : ∀ a, m.Hits (map a) W
  tube : ∀ a b, Osc m.X (map a) (map b) (m.α^n/4)
  apart : ∀ a b, a ≠ b → m.α^n ≤ dist (m.Anchor (map a)) (m.Anchor (map b))

def Reach (θ : ℝ) (n : ℕ) (h : ℝ) :=
  ∀ W : ℕ, ∃ B : ℕ, Nonempty (m.Packet θ n W B) ∧ h*n ≤ Real.log B

def Growth (θ h : ℝ) :=
  ∀ R : ℕ, ∃ n > R, m.Reach θ n h

abbrev Page (B T : ℕ) := Fin B × Bits T

end World

end WeakEmbeddings
