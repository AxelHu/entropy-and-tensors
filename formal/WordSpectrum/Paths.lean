import WordSpectrum.Edge
import WordSpectrum.Leading

/-! Synchronized first diagonals, one copy of the triangular ring for each basis word. -/
noncomputable section
namespace WordSpectrum
open BiasSpectrum Set Filter Topology
open scoped BigOperators Classical Ordinal

open scoped commutatorElement
variable {k : ℕ} {I R : Type} [CommRing R]

abbrev Board (k : ℕ) (I R : Type) := Square k ((Fin k → I) → R)

def stripe (k : ℕ) (x : I → R) : Board k I R :=
  edge (fun i j => x (j i))

lemma stripe_add (k : ℕ) (x y : I → R) :
    stripe k (x+y) = stripe k x + stripe k y :=
  edge_add (k:=k) (R:=(Fin k → I) → R) (fun i j => x (j i)) (fun i j => y (j i))

lemma stripe_band (k : ℕ) (x : I → R) : Band 1 (stripe k x) := edge_band _

@[simp] lemma stripe_zero (k : ℕ) : stripe k (0 : I → R) = 0 :=
  edge_zero

def Compatible (u : (Board k I R)ˣ) : Prop :=
  ∃ x : I → R, Band 2 (delta u - stripe k x)

lemma Compatible.band {u : (Board k I R)ˣ} (h : Compatible u) :
    Band 1 (delta u) := by
  obtain ⟨x,hx⟩ := h
  have he := (hx.down (b:=1) (by decide)).add (stripe_band k x)
  rwa [sub_add_cancel] at he

lemma combine {u v : (Board k I R)ˣ} {x y : I → R}
    (h : Band 2 (delta u - stripe k x)) (h' : Band 2 (delta v - stripe k y)) :
    Band 2 (delta (u*v) - stripe k (x+y)) := by
  have hu := Compatible.band (u:=u) ⟨x,h⟩
  have hv := Compatible.band (u:=v) ⟨y,h'⟩
  rw [delta_mul,stripe_add,show delta u + delta v + delta u * delta v -
    (stripe k x + stripe k y) = (delta u - stripe k x) + (delta v - stripe k y) +
      delta u * delta v by abel]
  exact (h.add h').add (hu.mul hv)

variable [Finite R] [Finite I]

def pathGroup (k : ℕ) (I R : Type) [CommRing R] [Finite R] [Finite I] :
    Subgroup (Board k I R)ˣ :=
  finiteSub Compatible
    ⟨0,by rw [stripe_zero,delta_one,sub_zero];exact band_zero _ _ _⟩
    (by rintro u v ⟨x,hx⟩ ⟨y,hy⟩;exact ⟨x+y,combine hx hy⟩)

lemma path_upper : upper (pathGroup k I R) := fun g => Compatible.band g.property

def readLabel (g : pathGroup (k+1) I R) (a : I) : R :=
  delta g.val 0 (Fin.succ 0) (fun _ => a)

lemma reads_label {g : pathGroup (k+1) I R} {x : I → R}
    (h : Band 2 (delta g.val - stripe (k+1) x)) : readLabel g = x := by
  have e := h 0 (Fin.succ 0) (by simp)
  rw [Matrix.sub_apply,sub_eq_zero] at e
  funext a;rw [readLabel,e];simp [stripe,edge]

lemma label_ok (g : pathGroup (k+1) I R) :
    Band 2 (delta g.val - stripe (k+1) (readLabel g)) := by
  obtain ⟨x,hx⟩ := g.property
  rw [reads_label (g:=g) hx]
  exact hx

lemma label_mul (g h : pathGroup (k+1) I R) :
    readLabel (g*h) = readLabel g + readLabel h :=
  reads_label (g:=g*h) (combine (label_ok g) (label_ok h))

lemma label_surj : Function.Surjective (readLabel (k:=k) (I:=I) (R:=R)) := by
  intro x
  have h := (stripe_band (k+1) x).nilpotent.isUnit_one_add
  have he : Band 2 (delta h.unit - stripe (k+1) x) := by
    rw [delta,h.unit_spec,add_sub_cancel_left,sub_self]
    exact band_zero _ _ _
  exact ⟨⟨h.unit,x,he⟩,reads_label (g:=⟨h.unit,x,he⟩) he⟩

end WordSpectrum
