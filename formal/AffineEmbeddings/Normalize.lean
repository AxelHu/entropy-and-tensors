import AffineEmbeddings.Model

/-! Bring any sufficiently small embedded cylinder into the compact band. -/

noncomputable section
namespace AffineEmbeddings
open Finset
open scoped Classical

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
variable {A : Type*}

namespace Model
variable (m : Model E F A)

def read (t : ℝ) (x : F) : List A :=
  if h : 0 < t ∧ x ∈ m.Y then (m.dst.stop m.up m.Mlt h.1 h.2).choose else []

lemma read_spec {t : ℝ} {x : F} (ht : 0 < t) (hx : x ∈ m.Y) :
    Cut m.ψ t (m.read t x) ∧ cyl m.ψ m.Y (m.read t x) x := by
  rw [read,dif_pos ⟨ht,hx⟩]
  exact (m.dst.stop m.up m.Mlt ht hx).choose_spec

def radius (ρ : ℝ) (u : List Bool) : ℝ := ρ*(word m.φ u).r/m.r

def trace (ρ : ℝ) (f : Emb E F) (u : List Bool) :=
  m.read (m.radius ρ u) (ev f ((word m.φ u).act m.z))

def sizeAt (ρ : ℝ) (u : List Bool) (v : List A) :=
  ρ*(word m.φ u).r/(word m.ψ v).r

def through (u : List Bool) (v : List A) := push (word m.φ u) (word m.ψ v)

variable {m} {ρ : ℝ} {f : Emb E F} {u : List Bool} {v : List A}

lemma radius_pos (m : Model E F A) (hp : 0 < ρ) (u : List Bool) :
    0 < m.radius ρ u := div_pos (mul_pos hp (word m.φ u).pos) m.rp

lemma Fits.trace_cut (hf : m.Fits f) (hp : 0 < ρ) (u : List Bool) :
    Cut m.ψ (m.radius ρ u) (m.trace ρ f u) :=
  (m.read_spec (m.radius_pos hp _) (hf _ (m.src.maps_word _ m.hz))).1

lemma Fits.trace_cyl (hf : m.Fits f) (hp : 0 < ρ) (hu : Upper ρ f)
    (u : List Bool) {x : E} (hx : x ∈ m.X) :
    cyl m.ψ m.Y (m.trace ρ f u) (ev f ((word m.φ u).act x)) := by
  have h := m.read_spec (m.radius_pos hp u) (hf _ (m.src.maps_word u m.hz))
  apply h.2.near h.1 m.dst m.up m.Mlt m.gap m.gp (hf _ (m.src.maps_word u hx))
  apply (hu.lip _ _).trans
  rw [Sim.dist_act,radius]
  calc
    _ ≤ ρ * ((word m.φ u).r * m.D) :=
      mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left (m.dx _ m.hz _ hx) (word m.φ u).pos.le) hp.le
    _ ≤ _ := by
      rw [← mul_assoc, ← mul_div_assoc, le_div_iff₀ m.rp, mul_assoc, mul_comm m.D m.r,
        mul_comm m.g]
      exact mul_le_mul_of_nonneg_left m.small (mul_pos hp (word m.φ u).pos).le

lemma through_fits (hf : m.Fits f) (hp : 0 < ρ) (hu : Upper ρ f) (u : List Bool) :
    m.Fits (m.through u (m.trace ρ f u) f) := by
  intro x hx
  rw [through, ev_push]
  exact (hf.trace_cyl hp hu u hx).back

lemma shape (hu : Upper ρ f) (hl : m.κ*ρ ≤ sizeOn m.X f)
    (u : List Bool) (v : List A) :
    Upper (m.sizeAt ρ u v) (m.through u v f) ∧
    m.κ*m.sizeAt ρ u v ≤ sizeOn m.X (m.through u v f) := by
  have hp := mul_pos (inv_pos.mpr (word m.ψ v).pos) (word m.φ u).pos
  constructor
  · intro x
    rw [through,norm_push_linear]
    apply (mul_le_mul_of_nonneg_left (hu _) hp.le).trans_eq
    rw [LinearIsometryEquiv.norm_map,sizeAt,div_eq_mul_inv]
    ring
  letI := m.dimE
  apply le_trans _ (sizeOn_push (m.src.maps_word u) (word m.ψ v) f)
  apply le_trans _ (mul_le_mul_of_nonneg_left hl hp.le)
  rw [sizeAt,div_eq_mul_inv]
  exact le_of_eq (by ring)

lemma band (h : Cut m.ψ (m.radius ρ u) v) (hs : m.radius ρ u < 1) :
    m.r ≤ m.sizeAt ρ u v ∧ m.sizeAt ρ u v ≤ m.r / m.b := by
  unfold sizeAt
  constructor
  · have h' := h.upper
    rw [radius,le_div_iff₀ m.rp,mul_comm] at h'
    exact (le_div_iff₀ (word m.ψ v).pos).mpr h'
  · have h' := h.lower m.lo hs
    rw [radius,← mul_div_assoc,div_lt_iff₀ m.rp,mul_comm m.b,mul_comm _ m.r] at h'
    exact (div_le_div_iff₀ (word m.ψ v).pos m.bp).mpr h'.le

lemma start (hp : 0 < ρ) (hf : m.Fits f) (hu : Upper ρ f)
    (hl : m.κ*ρ ≤ sizeOn m.X f) (hs : m.radius ρ u < 1) :
    m.Legal (m.sizeAt ρ u (m.trace ρ f u)) (m.through u (m.trace ρ f u) f) := by
  obtain ⟨h₁,h₂⟩ := band (hf.trace_cut hp u) hs
  exact ⟨h₁,h₂,through_fits hf hp hu u,(shape hu hl u _).1,(shape hu hl u _).2⟩

end Model

end AffineEmbeddings
