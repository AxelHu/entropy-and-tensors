import WeakEmbeddings.Desk
import AffineEmbeddings.Alignment

/-! Choose a minimum-entropy admissible labelling. There is no grid constant per scale. -/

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


open AdditiveGrowth
open AffineEmbeddings.Model (Turns no_turn)

namespace Desk
variable (s : m.Desk n) {V : Type*} {δ : ℝ} {u v : Bits n} {q : ℕ}

def Refines (δ : ℝ) (q : ℕ) (f : Bits n → V) :=
  ∀ u ∈ s.U, ∀ v ∈ s.U, f u = f v →
    (s.emit u).r = (s.emit v).r ∧ Turns (s.emit u) (s.emit v) |δ| ∧
    m.Near (s.update u) (s.update v) (m.α^q)

lemma best (δ : ℝ) (q : ℕ) :
    ∃ f : Bits n → Bits n, s.Refines δ q f ∧
      ∀ g : Bits n → Bits n, s.Refines δ q g → entropy s.U f ≤ entropy s.U g := by
  let I := univ.filter (fun f : Bits n → Bits n => s.Refines δ q f)
  have hn : I.Nonempty := by
    refine ⟨id,mem_filter.mpr ⟨mem_univ _,?_⟩⟩
    intro u _ v _ h
    change u = v at h
    subst u
    exact ⟨rfl,(no_turn _).mono (abs_nonneg _),fun x _ => by rw [dist_self]; exact (m.apow _).le⟩
  obtain ⟨f,hf,hh⟩ := I.exists_min_image (entropy s.U) hn
  exact ⟨f,(mem_filter.mp hf).2,fun g hg => hh g (mem_filter.mpr ⟨mem_univ _,hg⟩)⟩

def code (δ : ℝ) (q : ℕ) := (s.best δ q).choose
def load (δ : ℝ) (q : ℕ) := entropy s.U (s.code δ q)
def room (δ : ℝ) (q : ℕ) (u : Bits n) := fibre s.U (s.code δ q) (s.code δ q u)

lemma data (δ : ℝ) (q : ℕ) : s.Refines δ q (s.code δ q) := (s.best δ q).choose_spec.1

lemma room_ne (δ : ℝ) (q : ℕ) (hu : u ∈ s.U) : (s.room δ q u).Nonempty :=
  ⟨u,in_class hu _⟩

lemma room_eq (huv : s.code δ q u = s.code δ q v) : s.room δ q u = s.room δ q v := by
  unfold room
  rw [huv]

lemma room_info (hδ : 0 < δ) (hu : u ∈ s.U) (hv : v ∈ s.room δ q u) :
    v ∈ s.U ∧ (s.emit v).r = (s.emit u).r ∧ Turns (s.emit v) (s.emit u) δ ∧
      m.Near (s.update v) (s.update u) (m.α^q) := by
  obtain ⟨hh,he⟩ := class_spec.mp hv
  refine ⟨hh,?_⟩
  simpa only [abs_of_pos hδ] using s.data δ q v hh u hu he

lemma load_min (g : Bits n → V) (hg : s.Refines δ q g) : s.load δ q ≤ entropy s.U g := by
  let r (v : V) := if h : ∃ u, g u = v then h.choose else (fun _ : Fin n => false)
  have he (x : Bits n) : g (r (g x)) = g x := by
    unfold r
    rw [dif_pos (show ∃ y, g y = g x from ⟨_,rfl⟩)]
    exact Exists.choose_spec (show ∃ y, g y = g x from ⟨_,rfl⟩)
  have hh (x y : Bits n) : r (g x) = r (g y) ↔ g x = g y :=
    ⟨fun h => by simpa only [he] using congrArg g h,congrArg _⟩
  have hs : s.Refines δ q (r ∘ g) :=
    fun u hu v hv h => hg u hu v hv ((hh u v).mp h)
  apply ((s.best δ q).choose_spec.2 _ hs).trans_eq
  unfold entropy
  refine av_congr fun x _ => ?_
  have h : fibre s.U (r ∘ g) ((r ∘ g) x) = fibre s.U g (g x) := by
    ext y
    simp only [class_spec,Function.comp_apply,hh]
  unfold cost count
  rw [h]

end Desk
end World
end WeakEmbeddings
