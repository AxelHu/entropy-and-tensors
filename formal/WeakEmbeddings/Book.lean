import WeakEmbeddings.Level
import WeakEmbeddings.Prefix
import WeakEmbeddings.Reader

/-! Finite experiment: a packet, a witness at every leaf, and a coherent target readout. -/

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


lemma Bounds.lip {f : Emb E F} (hf : m.Bounds ρ f) (x y : E) :
    dist (ev f x) (ev f y) ≤ ρ * dist x y := by
  rw [dist_eq_norm,ev_sub,dist_eq_norm]
  exact hf.upper _

lemma Bounds.through {f : Emb E F} (hf : m.Bounds ρ f) (u : List Bool) (q : Sim F) :
    m.Bounds (m.scaleAt ρ u.length q) (push (word m.φ u) q f) := by
  have hp := mul_pos (inv_pos.mpr q.pos) (word m.φ u).pos
  constructor
  · intro x
    rw [norm_push_linear]
    apply (mul_le_mul_of_nonneg_left (hf.upper _) hp.le).trans_eq
    rw [LinearIsometryEquiv.norm_map,scaleAt,div_eq_mul_inv,m.word_ratio]
    ring
  letI := m.dimE
  apply le_trans _ (sizeOn_push (m.src.maps_word u) q f)
  apply le_trans _ (mul_le_mul_of_nonneg_left hf.lower hp.le)
  rw [scaleAt,div_eq_mul_inv,m.word_ratio]
  exact le_of_eq (by ring)

@[simp] lemma pre_length (i : ℕ) (ω : Bits T) : (pre i ω).length = i := frag_length _ _ _

structure Book (m : World E F A) (θ : ℝ) (T B : ℕ) extends m.Packet θ T T B where
  point : Page B T → E
  inX : ∀ a, point a ∈ m.X
  inY : ∀ a : Page B T, ev (map a.1) ((word m.φ (pre T a.2)).act (point a)) ∈ m.Y
  out : Page B T → ℕ → Sim F
  reads : Reads m.ψ m.Y (m.level θ scale)
    (fun a : Page B T => ev (map a.1) ((word m.φ (pre T a.2)).act (point a))) T out

lemma book [Fintype A] (p : m.Packet θ T T B) : Nonempty (m.Book θ T B) := by
  choose point hx hy using fun a : Page B T => p.hits a.1 _ (pre_length T a.2)
  obtain ⟨f,hf⟩ := reads_exists m.dst p.band.anti (p.band.lev_pos T) hy
  exact ⟨p,point,hx,hy,f,hf⟩

namespace Book
variable (e : m.Book θ T B) (a : Page B T)

def y := ev (e.map a.1) ((word m.φ (pre T a.2)).act (e.point a))

def seed (i : ℕ) := ev (e.map a.1) ((word m.φ (pre i a.2)).act m.z)

def tail (i : ℕ) := (word m.φ (frag a.2 i (T-i))).act (e.point a)

lemma tail_in (i : ℕ) : e.tail a i ∈ m.X := m.src.maps_word _ (e.inX a)

lemma leaf (hi : i ≤ T) :
    ev (e.map a.1) ((word m.φ (pre i a.2)).act (e.tail a i)) = e.y a := by
  have hx := pre_plus a.2 i (T-i)
  rw [Nat.add_sub_of_le hi] at hx
  rw [y,hx,word_act_cat,tail]

lemma valid (hi : i ≤ T) :
    Node m.ψ (m.level θ e.scale i) (e.out a i) ∧ (e.out a i).back (e.y a) ∈ m.Y :=
  e.reads.valid a i hi

lemma seed_bound (hi : i ≤ T) :
    dist (e.y a) (e.seed a i) ≤ m.D/m.b*m.α^i := by
  rw [← e.leaf a hi,seed]
  apply ((e.bounds a.1).lip _ _).trans
  rw [Sim.dist_act,m.word_ratio,pre_length]
  apply le_trans (mul_le_mul (e.band.top m.bp)
    (mul_le_mul_of_nonneg_left (m.dx _ (e.tail_in a i) _ m.hz) (m.apow _).le)
    (mul_nonneg (m.apow _).le dist_nonneg) (one_div_nonneg.mpr m.bp.le))
  exact le_of_eq (by ring)

end Book
end World
end WeakEmbeddings
