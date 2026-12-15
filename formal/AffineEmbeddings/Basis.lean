import AffineEmbeddings.Spread
import AffineEmbeddings.Marks

/-! A separated set of translations pays for the growth of a target history. -/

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

lemma fibre_spec {Ω B : Type*} {S : Finset Ω} {f : Ω → B} {b : B} {x : Ω} :
    x ∈ fibre S f b ↔ x ∈ S ∧ f x = b := mem_filter

lemma entropy_bound {Ω V : Type*} [h : DecidableEq V] {S : Finset Ω}
    (hs : S.Nonempty) (f : Ω → V) :
    entropy S f ≤ Real.log #(S.image f) := by
  have he : h = Classical.typeDecidableEq V := Subsingleton.elim _ _
  subst h
  exact entropy_upper hs f

omit [NormedSpace ℝ F] in
lemma pay_mesh {Ω B C : Type*} {S : Finset Ω} {f : Ω → B} {x : Ω}
    (g : Ω → C) (a : Ω → F) (hx : x ∈ S) {r : ℝ} (hr : 0 ≤ r)
    (h : ∀ i ∈ S, ∀ j ∈ S, f i = f j → dist (a i) (a j) ≤ 2*r → g i = g j) :
    reveal S f g x ≤ Real.log #(mesh ((fibre S f (f x)).image a) r) := by
  have hn : (fibre S f (f x)).Nonempty := ⟨x,fibre_spec.mpr ⟨hx,rfl⟩⟩
  apply Real.log_le_log (Nat.cast_pos.mpr (card_pos.mpr (hn.image g)))
  apply Nat.cast_le.mpr
  exact mesh_labels hr (fun _ hi _ hj => h _ (fibre_spec.mp hi).1 _ (fibre_spec.mp hj).1
    ((fibre_spec.mp hi).2.trans (fibre_spec.mp hj).2.symm))

def history (m : Model E F A) (ω : Bits T) (t : ℕ) (s : m.State) : List A :=
  s.emit (frag ω 0 t)

def group (P : Finset m.State) (ω : Bits T) (t : ℕ) (s : m.State) : Finset m.State :=
  fibre P (m.history ω t) (m.history ω t s)

def basis (P : Finset m.State) (ω : Bits T) (s : m.State) (t n : ℕ) : Finset F :=
  mesh ((group P ω t s).image fun a => (atDay a ω t).anchor) (2*m.unit n)

lemma basis_ne (hs : s ∈ P) (ω : Bits T) (t n : ℕ) : (basis P ω s t n).Nonempty :=
  mesh_ne (Finset.Nonempty.image (by exact ⟨s,fibre_spec.mpr ⟨hs,rfl⟩⟩ : (group P ω t s).Nonempty) _)
    (mul_pos (by norm_num) (m.unit_pos n)).le

lemma basis_sep (P : Finset m.State) (ω : Bits T) (s : m.State) (t n : ℕ) :
    separated (basis P ω s t n) (2*m.unit n) :=
  (mesh_spec _ (mul_pos (by norm_num : (0:ℝ) < 2) (m.unit_pos n)).le).2.1

lemma basis_rep {ω : Bits T} {x : F} (hx : x ∈ basis P ω s t n) :
    ∃ a ∈ P, m.history ω t a = m.history ω t s ∧ (atDay a ω t).anchor = x := by
  obtain ⟨a,ha,he⟩ := mem_image.mp ((mesh_spec _ (mul_pos (by norm_num : (0:ℝ)<2)
    (m.unit_pos n)).le).1 hx)
  exact ⟨a,(fibre_spec.mp ha).1,(fibre_spec.mp ha).2,he⟩

lemma basis_fee (h : m.Pool T P) (ω : Bits T)
    (hne : P.Nonempty) (hw : n + m.margin + t ≤ T) :
    entropy P (m.history ω (t+n)) - entropy P (m.history ω t) ≤
      av P (fun s => Real.log #(basis P ω s t n)) := by
  apply (entropy_diff_le_reveal hne _ _).trans
  apply av_le
  intro s hs
  apply pay_mesh _ (fun a => (atDay a ω t).anchor) hs (mul_pos (by norm_num) (m.unit_pos n)).le
  intro a ha b hb he hd
  dsimp only [history]
  rw [frag_cat, Nat.zero_add]
  exact h.branches ha hb he
    (by simpa only [frag_length] using hw)
    (by simpa only [frag_length] using hd)

end Model

end AffineEmbeddings
