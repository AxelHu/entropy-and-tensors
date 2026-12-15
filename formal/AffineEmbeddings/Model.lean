import AffineEmbeddings.Support
import AffineEmbeddings.Cylinder

/-! A compact normalization band with an explicit scalar register. -/

noncomputable section
namespace AffineEmbeddings
open Finset
open scoped Classical

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
variable {A : Type*}

structure Model (E F A : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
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
  g : ℝ
  gp : 0 < g
  gap : Gap ψ Y g
  D : ℝ
  D1 : 1 ≤ D
  dx : ∀ x ∈ X, ∀ y ∈ X, dist x y ≤ D
  dy : ∀ x ∈ Y, ∀ y ∈ Y, dist x y ≤ D
  r : ℝ
  rp : 0 < r
  small : r*D ≤ g
  κ : ℝ
  kp : 0 < κ

namespace Model
variable (m : Model E F A)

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

def Fits (f : Emb E F) : Prop := ∀ x ∈ m.X, ev f x ∈ m.Y

def Upper (ρ : ℝ) (f : Emb E F) : Prop :=
  ∀ u : E, ‖f.1 u‖ ≤ ρ*‖u‖

structure Legal (ρ : ℝ) (f : Emb E F) : Prop where
  low : m.r ≤ ρ
  high : ρ ≤ m.r/m.b
  fits : m.Fits f
  upper : Upper ρ f
  lower : m.κ*ρ ≤ sizeOn m.X f

def admissible : Set (Emb E F) := {f | ∃ ρ, m.Legal ρ f}

lemma Legal.pos {m : Model E F A} {ρ : ℝ} {f : Emb E F} (h : m.Legal ρ f) :
    0 < ρ := m.rp.trans_le h.low

lemma chains : AdditiveGrowth.chainBound m.Y (m.D/m.g) :=
  m.gap.chains m.gp m.dst m.up m.Mlt m.dp.le m.dy

lemma Upper.lip {ρ : ℝ} {f : Emb E F} (h : Upper ρ f) (x y : E) :
    dist (ev f x) (ev f y) ≤ ρ * dist x y := by
  rw [dist_eq_norm,ev_sub,dist_eq_norm]
  exact h _

/-- A state carries a scale in addition to its ambient affine map. -/
structure State where
  size : ℝ
  emb : Emb E F
  law : m.Legal size emb

lemma State.pos {m : Model E F A} (x : m.State) : 0 < x.size := x.law.pos
lemma State.ok {m : Model E F A} (x : m.State) : x.emb ∈ m.admissible := ⟨_,x.law⟩

end Model

end AffineEmbeddings
