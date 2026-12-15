import WeakEmbeddings.Peers
import WeakEmbeddings.MeshProbe

/-! Count next labels using a mesh of all retained peers. No unique cylinder address is needed. -/

noncomputable section
namespace WeakEmbeddings
open Finset
open scoped Classical

open AffineEmbeddings


lemma mesh_cover {Ω F V : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {r : ℝ}
    {I : Finset Ω} {M : ℕ} (f : Ω → F) (g : Ω → V)
    (hr : 0 ≤ r) (h : ∀ x ∈ I, ∃ P : Finset V, #P ≤ M ∧
      ∀ y ∈ I, dist (f y) (f x) ≤ r → g y ∈ P) :
    #(I.image g) ≤ #(mesh (I.image f) r) * M := by
  let D := mesh (I.image f) r
  have hm (u) : ∃ P : Finset V, #P ≤ M ∧
      ∀ y ∈ I, u ∈ D → dist (f y) u ≤ r → g y ∈ P := by
    by_cases hu : u ∈ D
    · obtain ⟨x,hx,rfl⟩ := mem_image.mp ((mesh_spec (I.image f) hr).1 hu)
      obtain ⟨P,hp,hP⟩ := h x hx
      exact ⟨P,hp,fun y hy _ hd => hP y hy hd⟩
    exact ⟨∅,by simp,fun _ _ h => (hu h).elim⟩
  choose P hP hh using hm
  have hs : I.image g ⊆ D.biUnion P := by
    intro z hz
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hz
    obtain ⟨u,hu,hd⟩ := (mesh_spec (I.image f) hr).2.2 _ (mem_image_of_mem _ hx)
    exact mem_biUnion.mpr ⟨u,hu,hh _ _ hx hu hd⟩
  apply (card_le_card hs).trans
  apply card_biUnion_le.trans
  simpa using sum_le_sum (s:=D) fun u _ => hP u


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

def pin (l t : ℕ) (b : Page B T) := m.Anchor (e.state b l t)

def canvas (l H W L t K : ℕ) :=
  mesh ((e.peers a l H W L t).image (e.pin l t)) (m.step K)

lemma canvas_ne (l H W L t K : ℕ) : (e.canvas a l H W L t K).Nonempty :=
  mesh_ne ⟨_,mem_image_of_mem _ (e.copeer a l H W L t)⟩ (m.step_pos K).le

lemma canvas_sep (l H W L t K : ℕ) : separated (e.canvas a l H W L t K) (m.step K) :=
  (mesh_spec _ (m.step_pos _).le).2.1

lemma canvas_page {x : F} (hx : x ∈ e.canvas a l H W L t K) :
    ∃ b ∈ e.peers a l H W L t, e.pin l t b = x :=
  mem_image.mp ((mesh_spec _ (m.step_pos K).le).1 hx)

lemma pin_near (he : e.history l t b = e.history l t a)
    (hl : l ≤ t) (ht : t+4*K ≤ T) (hp : dist (e.pin l t b) (e.pin l t a) ≤ m.step K) :
    dist (e.y b) (e.y a) ≤ m.width*m.level θ e.scale (t+4*K-l) := by
  obtain ⟨hw,hq⟩ := (e.equiv_history a).mp he
  unfold pin at hp
  rw [e.state_anchor,e.state_anchor,hq,Sim.dist_back,inv_mul_le_iff₀ (e.node a l t).pos] at hp
  have h₁ := hp.trans (mul_le_mul_of_nonneg_right
    (e.node_bounds a l (show t ≤ T by omega)).2 (m.step_pos K).le)
  rw [step,div_mul_eq_mul_div,← mul_assoc,mul_right_comm,← pow_add,
    show t-l+4*K=t+4*K-l by omega] at h₁
  have h₂ := (e.tube b.1 a.1).shift (m.src.maps_word (pre T a.2) m.hz)
    (m.src.maps_word (pre t a.2) m.hz)
  have hs : dist (e.seed b T) (e.seed a T) ≤ dist (e.seed b t) (e.seed a t) + m.α^T/4 := by
    unfold seed
    rw [hw]
    exact h₂
  let i := t+4*K-l
  have hij : m.α^T ≤ m.α^i := m.pow_antitone (by unfold i;omega)
  have hh := mul_le_mul_of_nonneg_left hij (zero_le_one.trans (m.D1.trans m.Db))
  have he' : (m.α^i*2)/m.b ≤ 2*(m.D/m.b*m.α^i) := by
    rw [div_le_iff₀ m.bp]
    convert mul_le_mul_of_nonneg_left m.D1 (show (0:ℝ) ≤ m.α^i*2 from
      mul_nonneg (m.apow i).le (by norm_num)) using 1
    · ring
    field_simp [m.bp.ne']
  apply le_trans _ (mul_le_mul_of_nonneg_left (e.band.lev i).1 m.width_pos.le)
  apply (dist_triangle _ (e.seed b T) _).trans
  apply (add_le_add le_rfl (dist_triangle _ (e.seed a T) _)).trans
  rw [dist_comm (e.seed a _),width]
  have hD := le_mul_of_one_le_left (m.apow T).le (m.D1.trans m.Db)
  linarith only [hs,h₁,he',e.seed_bound b (le_refl T),e.seed_bound a (le_refl T),
    hh,hD,m.apow T]

end Book
end World
end WeakEmbeddings
