import WeakEmbeddings.Flow
import WeakEmbeddings.Gaps
import WeakEmbeddings.RichBlock

/-! Transfer radii and conditional cells for the posterior experiment. -/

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


lemma basic_scale (m : World E F A) : m.D/m.b ≤ m.reachRadius := by
  rw [reachRadius,div_le_div_iff₀ m.bp (mul_pos m.bp m.bp),← mul_assoc]
  have hh := mul_le_mul_of_nonneg_left m.blt.le (mul_pos m.dp m.bp).le
  nlinarith only [hh,mul_pos m.dp m.bp]

lemma normalized_dist {f : Emb E F} (hf : m.Bounds ρ f)
    (ht : θ ≤ 1) (hb : Band (θ*m.α^l) ρ m.b) {x y : E} (hx : x ∈ m.X) (hy : y ∈ m.X) :
    dist (ev f x) (ev f y) ≤ m.margin l / 2 := by
  apply (hf.lip x y).trans
  apply (mul_le_mul hb.hi (m.dx _ hx _ hy) dist_nonneg
    (div_nonneg hb.positive.le m.bp.le)).trans
  have he := mul_le_mul_of_nonneg_right ht (m.apow l).le
  apply (mul_le_mul_of_nonneg_right
    (div_le_div_of_nonneg_right he m.bp.le) m.dp.le).trans
  rw [margin]
  exact le_of_eq (by ring)

namespace Book
variable (e : m.Book θ T B) (a : Page B T)

lemma gap_width (hl : l ≤ i) (hi : i ≤ T) :
    (e.node a l i).r * (8 * m.margin l) ≤ m.reachRadius * m.α^i := by
  apply (mul_le_mul_of_nonneg_right (e.node_bounds a l hi).2
    (mul_nonneg (by norm_num) (m.margin_pos _).le)).trans
  rw [margin,reachRadius]
  have he : m.α^i = m.α^(i-l)*m.α^l := by rw [← pow_add,Nat.sub_add_cancel hl]
  rw [he]
  exact le_of_eq (by ring)

def old (r : Fin B) (i H : ℕ) (ω : Bits T) := e.out (r,ω) (i-H)

def gap (i H l : ℕ) := Guards m.Y e.y e.out (i-H) (i-l) (e.out a (i-H))
  (e.node a l i) (e.seed a i) (m.reachRadius*m.α^i)

def ready (i H W : ℕ) := Ready i W (e.old a.1 i H) a.2

def Same (b : Page B T) (i H : ℕ) : Prop :=
  b.1 = a.1 ∧ pre i b.2 = pre i a.2 ∧ e.out b (i-H) = e.out a (i-H)

lemma same_key {ω : Bits T} :
    e.Same a (a.1,ω) i H ↔ key i (e.old a.1 i H) ω = key i (e.old a.1 i H) a.2 := by
  simp [Same,key,old]

lemma same_seed {b : Page B T} (h : e.Same a b i H) : e.seed b i = e.seed a i := by
  rw [seed,seed,h.1,h.2.1]

lemma same_node {b : Page B T} (h : e.Same a b i H) (ha : e.gap a i H l)
    (hi : i ≤ T) : e.node b l i = e.node a l i := by
  apply ha.codes b h.2.2
  rw [← e.same_seed a h]
  exact (e.seed_bound b hi).trans
    (mul_le_mul_of_nonneg_right m.basic_scale (m.apow _).le)

lemma same_gap {b : Page B T} (h : e.Same a b i H) (ha : e.gap a i H l)
    (hi : i ≤ T) : e.gap b i H l := by
  rw [gap,h.2.2,e.same_node a h ha hi,e.same_seed a h]
  exact ha

lemma same_ready {b : Page B T} (h : e.Same a b i H) (ha : e.ready a i H W) :
    e.ready b i H W := by
  rcases b with ⟨r,ω⟩
  have he : r = a.1 := h.1
  subst r
  exact Ready.congr ha ((e.same_key a).mp h)

lemma same_state {b : Page B T} (h : e.Same a b i H) (ha : e.gap a i H l)
    (hi : i ≤ T) : e.state b l i = e.state a l i := by
  rw [state,state,e.same_node a h ha hi,h.1,h.2.1]

lemma same_strength {b : Page B T} (h : e.Same a b i H) (ha : e.gap a i H l)
    (hi : i ≤ T) : e.strength b l i = e.strength a l i := by
  rw [strength,strength,e.same_node a h ha hi]

end Book
end World
end WeakEmbeddings
