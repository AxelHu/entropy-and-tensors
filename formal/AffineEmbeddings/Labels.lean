import AffineEmbeddings.Colors
import AffineEmbeddings.Basis

/-! A stopping dictionary for equal-scale perturbations. -/

noncomputable section
namespace AffineEmbeddings
open Finset
open scoped Classical

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
variable {A : Type*}

open AdditiveGrowth

namespace Model
variable {m : Model E F A} {P : Finset m.State} {s : m.State} {T t n : ℕ}

variable {δ : ℝ} {p : m.Palette δ} {u v : Bits n} {q : ℕ}

def State.fin (s : m.State) (u : Bits n) : m.State := s.step (List.ofFn u)
def State.out (s : m.State) (u : Bits n) : List A := s.emit (List.ofFn u)
def State.speed (s : m.State) (u : Bits n) : ℝ := (word m.ψ (s.out u)).r

def label (p : m.Palette δ) (s : m.State) (q : ℕ) (u : Bits n) :=
  (s.speed u,p.paint (s.out u),
    fun x : ↥m.X => m.read (m.α^q) (ev (s.fin u).emb x.val))

def choices (p : m.Palette δ) (s : m.State) (q : ℕ) (u : Bits n) : Finset (Bits n) :=
  fibre univ (label p s q) (label p s q u)

lemma mem_choices : v ∈ choices p s q u ↔ label p s q v = label p s q u := by
  rw [choices,fibre_spec,and_iff_right (mem_univ _)]

lemma choices_ne (p : m.Palette δ) (s : m.State) (q : ℕ) (u : Bits n) :
    (choices p s q u).Nonempty := ⟨u,mem_choices.mpr rfl⟩

lemma label_data (h : label p s q u = label p s q v) :
    s.speed u = s.speed v ∧ p.paint (s.out u) = p.paint (s.out v) ∧
    m.Near (s.fin u).emb (s.fin v).emb (m.D*m.α^q) := by
  simp only [label,Prod.mk.injEq] at h
  refine ⟨h.1,h.2.1,?_⟩
  intro x hx
  obtain ⟨hc,hu⟩ := m.read_spec (m.apow q) ((s.fin u).law.fits x hx)
  have hv := (m.read_spec (m.apow q) ((s.fin v).law.fits x hx)).2
  have he : m.read (m.α^q) (ev (s.fin u).emb x) =
      m.read (m.α^q) (ev (s.fin v).emb x) := congrFun h.2.2 ⟨x,hx⟩
  rw [← he] at hv
  rw [mul_comm]
  exact hu.close hv hc m.dp.le m.dy

lemma label_same (hb : s.speed u = s.speed v) (hp : p.paint (s.out u) = p.paint (s.out v))
    (hn : m.Near (s.fin u).emb (s.fin v).emb (m.g*m.α^q)) :
    label p s q u = label p s q v := by
  simp only [label,Prod.mk.injEq]
  refine ⟨hb,hp,?_⟩
  funext ⟨x,hx⟩
  obtain ⟨hc,hu⟩ := m.read_spec (m.apow q) ((s.fin u).law.fits x hx)
  obtain ⟨hc',hv⟩ := m.read_spec (m.apow q) ((s.fin v).law.fits x hx)
  exact hu.inj hv hc hc' m.dst m.gap m.gp (hn _ hx)

def load (p : m.Palette δ) (s : m.State) (n q : ℕ) : ℝ :=
  entropy (univ : Finset (Bits n)) (label p s q)

lemma same_radius (s : m.State) (u v : Bits n) :
    m.radius s.size (List.ofFn u) = m.radius s.size (List.ofFn v) := by
  rw [radius,radius,m.word_ratio,m.word_ratio,List.length_ofFn,List.length_ofFn]

lemma label_output [Fintype A] {j : ℕ} (h : s.emb ∉ m.bad n j)
    (hq : m.D*m.α^q ≤ m.α^j) (he : label p s q u = label p s q v) :
    s.out u = s.out v := by
  by_contra hne
  obtain ⟨hb,_,hn⟩ := label_data he
  have hl (w : Bits n) : (s.out w).length ≤ m.delay*n :=
    mem_short.mp (s.emit_mem (by simp))
  refine h ⟨u,v,s.out u,s.out v,(fun h => hne (congrArg s.out h)),hl u,hl v,hb,hn.mono hq,?_⟩
  intro x hx
  have hu : Cut m.ψ (m.radius s.size (List.ofFn v)) (s.out u) := by
    rw [same_radius s v u]; exact s.cut _
  have hv : Cut m.ψ (m.radius s.size (List.ofFn v)) (s.out v) := s.cut _
  obtain ⟨z,hz,hz'⟩ := s.location (List.ofFn u) hx
  obtain ⟨y,hy,hy'⟩ := s.location (List.ofFn v) hx
  have hr := (s.radius_bounds (List.ofFn v)).1
  rw [List.length_ofFn] at hr
  rw [← hz',← hy']
  exact (mul_le_mul_of_nonneg_left hr m.gp.le).trans
    (hu.gap hv hne m.dst m.gap m.gp hz hy).le

end Model
end AffineEmbeddings
