import WeakEmbeddings.Protection
import WeakEmbeddings.Allowance
import WeakEmbeddings.Late

/-! Terminal peers share the complete input and the presently observed target node. -/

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

namespace Book
variable (e : m.Book θ T B) (a : Page B T)
variable {R K z J t : ℕ} {δ : ℝ}

open AdditiveGrowth
variable {b : Page B T} {L : ℕ}

def history (l t : ℕ) (a : Page B T) := (a.2, e.node a l t)

def group (l t : ℕ) :=
  fibre univ (e.history l t) (e.history l t a)

lemma joined (l t : ℕ) : a ∈ e.group a l t := in_class (mem_univ _) _

lemma member : b ∈ e.group a l t ↔ e.history l t b = e.history l t a := by
  simp [group,fibre]

lemma equiv_history :
    e.history l t b = e.history l t a ↔ b.2 = a.2 ∧ e.node b l t = e.node a l t :=
  Prod.mk.injEq _ _ _ _ |>.to_iff

def peers (l H W L t : ℕ) :=
  if e.Clear a l H W L t then (e.group a l t).filter (fun b => e.Clear b l H W L t)
  else {a}

lemma copeer (l H W L t : ℕ) : a ∈ e.peers a l H W L t := by
  unfold peers
  split
  · exact mem_filter.mpr ⟨e.joined a l t,by assumption⟩
  exact mem_singleton_self _

lemma relates (hb : b ∈ e.peers a l H W L t) :
    e.history l t b = e.history l t a ∧ (e.Clear b l H W L t ↔ e.Clear a l H W L t) ∧
      (¬e.Clear a l H W L t → b = a) := by
  unfold peers at hb
  split at hb
  · rename_i ha
    obtain ⟨h₁,h₂⟩ := mem_filter.mp hb
    exact ⟨(e.member a).mp h₁,iff_of_true h₂ ha,fun h => (h ha).elim⟩
  rw [mem_singleton.mp hb]
  exact ⟨rfl,Iff.rfl,fun _ => rfl⟩

lemma peer_disp (he : e.history l t b = e.history l t a) (ht : t ≤ T)
    {x : E} (hx : x ∈ m.X) :
    dist (ev (e.map b.1) x) (ev (e.map a.1) x) ≤ m.width*m.α^(t-l) := by
  obtain ⟨hw,hp⟩ := (e.equiv_history a).mp he
  let y := (word m.φ (pre T a.2)).act m.z
  apply ((e.tube b.1 a.1).shift hx (show y ∈ m.X from m.src.maps_word _ m.hz)).trans
  have hh : dist (e.y b) (e.y a) ≤ m.D/m.b*m.α^(t-l) := by
    have hb : (e.node a l t).back (e.y b) ∈ m.Y := by
      rw [← hp]
      exact (e.valid b (i:=t-l) (by omega)).2
    have hy := m.dy _ hb ((e.node a l t).back (e.y a)) (e.valid a (i:=t-l) (by omega)).2
    rw [Sim.dist_back,inv_mul_le_iff₀ (e.node a l t).pos] at hy
    apply hy.trans
    apply (mul_le_mul_of_nonneg_right (e.node_bounds a l ht).2 m.dp.le).trans
    exact le_of_eq (by ring)
  have hb := e.seed_bound b (le_refl T)
  have ha := e.seed_bound a (le_refl T)
  have hne : 1 ≤ m.D/m.b := m.D1.trans m.Db
  have hl := m.pow_antitone (show t-l ≤ T by omega)
  have hc := mul_le_mul_of_nonneg_left hl (zero_le_one.trans hne)
  have ht' := le_mul_of_one_le_left (m.apow T).le hne
  have hs : dist (e.seed b T) (e.seed a T) ≤ 3*(m.D/m.b*m.α^(t-l)) := by
    apply (dist_triangle _ (e.y b) _).trans
    apply (add_le_add le_rfl (dist_triangle _ (e.y a) _)).trans
    rw [dist_comm (e.seed b _)]
    linarith only [hh,hb,ha,hc]
  unfold seed at hs
  rw [hw] at hs
  unfold width
  unfold y
  linarith only [hs,hc,ht',m.apow T]

lemma peer_osc (he : e.history l t b = e.history l t a) (ht : t+W ≤ T) :
    Osc m.X (e.state b l t) (e.state a l t) (m.α^W/m.b/4) := by
  obtain ⟨hw,hp⟩ := (e.equiv_history a).mp he
  unfold state
  rw [hw,hp]
  apply ((e.tube b.1 a.1).push (m.src.maps_word _) _).mono
  rw [div_le_iff₀ (e.node a l t).pos]
  apply le_trans _ (mul_le_mul_of_nonneg_left
    (e.node_bounds a l (show t ≤ T by omega)).1
    (div_nonneg (div_nonneg (m.apow W).le m.bp.le) (by norm_num)))
  apply (div_le_div_of_nonneg_right
    (m.pow_antitone (show W+(t-l) ≤ T by omega)) (by norm_num : (0:ℝ) ≤ 4)).trans
  dsimp only
  rw [pow_add]
  exact le_of_eq (by field_simp [m.bp.ne'])

end Book
end World
end WeakEmbeddings
