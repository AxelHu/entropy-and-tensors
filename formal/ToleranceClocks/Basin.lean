import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.Convex.Radon
import Mathlib.Analysis.Convex.Topology
import Mathlib.Topology.MetricSpace.HausdorffDistance
import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Order.Lattice
import ToleranceTrees.Collapse

/-! Continuous strictly convex costs with a fixed extra term indexed by none. -/
noncomputable section
namespace ToleranceClocks
open Finset ToleranceTrees
open scoped Classical

structure Basin (V : Type) (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] where
  X : Set E
  cp : IsCompact X
  cv : Convex ℝ X
  ne : X.Nonempty
  fee : Option V → E → ℝ
  cont : ∀ i, Continuous (fee i)
  strict : ∀ i, StrictConvexOn ℝ Set.univ (fee i)

variable {V : Type} [DecidableEq V] {E : Type*} [NormedAddCommGroup E]
  [InnerProductSpace ℝ E]

namespace Basin
variable {p : Basin V E} {r : V → ℝ} {S T : Finset V} {x : E}

def labels (S : Finset V) := insert none (S.image some)

@[simp] lemma ground (S : Finset V) : none ∈ labels S := mem_insert_self _ _
@[simp] lemma active {i : V} : some i ∈ labels S ↔ i ∈ S := by simp [labels]

def bill (p : Basin V E) (r : V → ℝ) (i : Option V) (x : E) :=
  p.fee i x - i.elim 0 r

omit [DecidableEq V] in
lemma bill_strict (p : Basin V E) (r : V → ℝ) (i : Option V) :
    StrictConvexOn ℝ Set.univ (p.bill r i) := by
  simpa only [bill,sub_eq_add_neg,Pi.add_def] using
    (p.strict i).add_const (-(i.elim 0 r))

def total (p : Basin V E) (r : V → ℝ) (S : Finset V) (x : E) :=
  (labels S).sup' ⟨none,ground S⟩ (fun i => p.bill r i x)

lemma exists_best (p : Basin V E) (r : V → ℝ) (S : Finset V) :
    ∃ x ∈ p.X, IsMinOn (p.total r S) p.X x :=
  p.cp.exists_isMinOn p.ne (Continuous.finset_sup'_apply
    (f:=p.bill r) (s:=labels S) ⟨none,ground S⟩
    (fun i _ => (p.cont i).sub continuous_const)).continuousOn

def point (p : Basin V E) (r : V → ℝ) (S : Finset V) :=
  (p.exists_best r S).choose

def val (p : Basin V E) (r : V → ℝ) (S : Finset V) :=
  p.total r S (p.point r S)

lemma inside (p : Basin V E) (r : V → ℝ) (S : Finset V) :
    p.point r S ∈ p.X := (p.exists_best r S).choose_spec.1

lemma optimal (p : Basin V E) (r : V → ℝ) (S : Finset V) (hx : x ∈ p.X) :
    p.val r S ≤ p.total r S x := (p.exists_best r S).choose_spec.2 hx

lemma term {i : Option V} (p : Basin V E) (r : V → ℝ) (hi : i ∈ labels S) :
    p.bill r i (p.point r S) ≤ p.val r S :=
  le_sup' (fun j => p.bill r j (p.point r S)) hi

lemma all_le (hx : x ∈ p.X) {a : ℝ} (h : ∀ i ∈ labels S, p.bill r i x ≤ a) :
    p.val r S ≤ a :=
  (p.optimal r S hx).trans ((sup'_le_iff _ _).mpr h)

lemma all_lt (hx : x ∈ p.X) {a : ℝ} (h : ∀ i ∈ labels S, p.bill r i x < a) :
    p.val r S < a :=
  lt_of_le_of_lt (p.optimal r S hx) ((sup'_lt_iff _).mpr h)

lemma upstream (hs : S ⊆ T) : labels S ⊆ labels T :=
  insert_subset_insert _ (image_mono _ hs)

lemma mono (p : Basin V E) (r : V → ℝ) : Monotone (p.val r) := by
  intro S T h
  exact all_le (p.inside r T) (fun _ hi => p.term r (upstream h hi))

end Basin

end ToleranceClocks
