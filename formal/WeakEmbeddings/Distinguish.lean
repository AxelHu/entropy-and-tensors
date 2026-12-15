import WeakEmbeddings.Protection

/-! Two relative outputs are equal whenever the observed input images get too close. -/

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


lemma four_scale (m : World E F A) : 4*(m.D/m.b) ≤ m.reachRadius := by
  rw [reachRadius,← mul_div_assoc,div_le_div_iff₀ m.bp (mul_pos m.bp m.bp)]
  have hh := mul_le_mul_of_nonneg_left m.blt.le (mul_pos m.dp m.bp).le
  nlinarith only [hh,mul_pos m.dp m.bp]

namespace Book
variable (e : m.Book θ T B) (a b : Page B T)

def loc (i : ℕ) (x : E) := ev (e.map a.1) ((word m.φ (pre i a.2)).act x)

lemma loc_close {x y : E} (hx : x ∈ m.X) (hy : y ∈ m.X) :
    dist (e.loc a i x) (e.loc a i y) ≤ m.D/m.b*m.α^i := by
  apply ((e.bounds a.1).lip _ _).trans
  rw [Sim.dist_act,m.word_ratio,pre_length]
  apply le_trans (mul_le_mul (e.band.top m.bp)
    (mul_le_mul_of_nonneg_left (m.dx _ hx _ hy) (m.apow _).le)
    (mul_nonneg (m.apow _).le dist_nonneg) (one_div_nonneg.mpr m.bp.le))
  exact le_of_eq (by ring)

lemma loc_back (l i n : ℕ) (x : E) :
    (e.node a l i).back (e.loc a (i+n) x) =
      ev (e.state a l i) ((word m.φ (List.ofFn (block a.2 i n))).act x) :=
  (e.day_pre a i n x).symm

lemma compare (hl : l ≤ i) (ht : i+n ≤ T)
    (hg : e.gap a (i+n) (n+l) l) (he : e.node b l i = e.node a l i)
    {x : E} (hx : x ∈ m.X)
    (hd : dist (ev (e.state a l i) ((word m.φ (List.ofFn (block a.2 i n))).act x))
        (ev (e.state b l i) ((word m.φ (List.ofFn (block b.2 i n))).act x)) ≤
      m.margin l*m.b*m.α^n) :
    e.flow a l i (i+n) = e.flow b l i (i+n) := by
  rw [← e.loc_back,← e.loc_back,he,Sim.dist_back,← div_eq_inv_mul,
    div_le_iff₀ (e.node a l i).pos,mul_comm] at hd
  have hd' := hd.trans (e.flow_width a hl ht)
  have h₁ : dist (e.y b) (e.loc b (i+n) x) ≤ m.D/m.b*m.α^(i+n) := by
    rw [← e.leaf b ht]
    exact e.loc_close b (e.tail_in b _) hx
  have h₂ : dist (e.loc a (i+n) x) (e.seed a (i+n)) ≤ m.D/m.b*m.α^(i+n) :=
    e.loc_close a hx m.hz
  have hd'' : dist (e.y b) (e.seed a (i+n)) ≤ m.reachRadius*m.α^(i+n) := by
    rw [dist_comm] at hd'
    apply (dist_triangle4 _ (e.loc b (i+n) x) (e.loc a (i+n) x) _).trans
    linarith only [h₁,h₂,hd',mul_le_mul_of_nonneg_right m.four_scale (m.apow (i+n)).le]
  have hc := hg.codes b (by rw [show i+n-(n+l) = i-l by omega];exact he) hd''
  change e.node b l (i+n) = e.node a l (i+n) at hc
  rw [flow,flow,he,hc]

end Book
end World
end WeakEmbeddings
