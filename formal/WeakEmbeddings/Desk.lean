import WeakEmbeddings.Protection
import WeakEmbeddings.Multiplicity

/-! A local readout table and its testable properties. -/

noncomputable section
namespace WeakEmbeddings
open Finset
open scoped Classical

open AffineEmbeddings

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
variable {A : Type*}

namespace World
variable {m : World E F A} {n W T B i j k d l H : ℕ} {θ ρ : ℝ}


structure Desk (m : World E F A) (n : ℕ) where
  ρ : ℝ
  f : Emb E F
  U : Finset (Bits n)
  emit : Bits n → Sim F

namespace Desk
variable (s : m.Desk n)

def update (u : Bits n) := push (word m.φ (List.ofFn u)) (s.emit u) s.f

structure Valid (θ : ℝ) (l : ℕ) : Prop where
  band : Band (θ*m.α^l) s.ρ m.b
  bounds : m.Bounds s.ρ s.f
  cut : ∀ u ∈ s.U, Node m.ψ (m.level (θ*m.α^l) s.ρ n) (s.emit u)
  hit : ∀ u ∈ s.U, ∃ x ∈ m.X, ev (s.update u) x ∈ m.Y
  guard : ∀ u ∈ s.U, m.Protects l (s.emit u) (s.update u)
  sep : ∀ u ∈ s.U, ∀ v ∈ s.U, s.emit u ≠ s.emit v →
    ∀ x ∈ m.X, m.margin l*m.b*m.α^n ≤
      dist (ev s.f ((word m.φ (List.ofFn u)).act x)) (ev s.f ((word m.φ (List.ofFn v)).act x))

def many : Prop := 2^n ≤ 2*#s.U

variable {s} {u v : Bits n}

lemma many.ne (h : s.many) : s.U.Nonempty := by
  unfold many at h
  exact card_pos.mp (by have : 0 < 2^n := pow_pos (by decide) _;omega)

lemma Valid.next (hs : s.Valid θ l) (hu : u ∈ s.U) :
    Band (θ*m.α^l) (m.scaleAt s.ρ n (s.emit u)) m.b :=
  hs.band.next (hs.cut u hu)

lemma Valid.next_bounds (hs : s.Valid θ l) (_hu : u ∈ s.U) :
    m.Bounds (m.scaleAt s.ρ n (s.emit u)) (s.update u) := by
  simpa only [List.length_ofFn] using hs.bounds.through (List.ofFn u) (s.emit u)

lemma Valid.short [Fintype A] (hs : s.Valid θ l) (hu : u ∈ s.U) :
    ∃ w ∈ AffineEmbeddings.short A (m.delay*n), word m.ψ w = s.emit u :=
  short_node hs.band (hs.cut u hu) le_rfl

lemma Valid.separates [Fintype A] (hs : s.Valid θ l) (h : s.f ∉ m.bad l n j)
    (hu : u ∈ s.U) (hv : v ∈ s.U) (hr : (s.emit u).r = (s.emit v).r)
    (hd : m.Near (s.update u) (s.update v) (m.α^j)) : s.emit u = s.emit v := by
  by_contra he
  obtain ⟨w,hw,hw'⟩ := hs.short hu
  obtain ⟨z,hz,hz'⟩ := hs.short hv
  apply h
  refine ⟨u,v,w,z,fun e => he (congrArg _ e),mem_short.mp hw,mem_short.mp hz,
    by rw [hw',hz',hr],?_,hs.sep u hu v hv he⟩
  rw [through,through,hw',hz']
  exact hd

end Desk
end World
end WeakEmbeddings
