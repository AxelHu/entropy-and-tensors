import WeakEmbeddings.Starting

/-! Every restricted Minkowski sum lies in a thin tube of finite-probe maps for one and the same terminal set. -/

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

variable {K L R P c t s j' : ℕ} {δ ε : ℝ}

open AffineEmbeddings.Model (Turns unwind no_turn aligned turn_estimate norm_delta
  norm_unwind delta_triangle)
variable {u v : List Bool} {x : F} {q p : Sim F} {f g : Emb E F}


def Tube (m : World E F A) (ρ : ℝ) (K P : ℕ) (Y : Set F) (g : Emb E F) (S : Finset F) :=
  ∀ x ∈ S, ∃ f, m.Bounds ρ f ∧ m.TestsIn f Y P ∧
    Osc m.X f g (m.α^(4*K)/8) ∧ dist x (m.Anchor f) ≤ m.α^(4*K)/128

variable [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]

lemma Plan.tail_osc (h : m.Plan l K L R P δ ε) :
    m.α^P/m.b/4 ≤ m.α^(4*K)/128 := by
  apply le_trans _ h.tail
  rw [div_mul_eq_mul_div]
  apply (div_le_self (div_pos (m.apow _) m.bp).le (by norm_num : (1:ℝ) ≤ 4)).trans
  exact div_le_div_of_nonneg_right (le_mul_of_one_le_left (m.apow _).le m.D1) m.bp.le

namespace Book
variable (e : m.Book θ T B) (a : Page B T)
variable {b : Page B T} {I : Finset ℕ} {V : ℕ}
open scoped Pointwise

lemma realize (h : m.Plan l K L R P δ ε) (hc : #I ≤ L) (hg : m.margin l ≤ 1)
    (ht : t+W ≤ T) (hr : l ≤ R) (hh : V+l ≤ H) (hw : V+P ≤ W)
    (hs : Model.Schedule n R t I) (ha : e.Current a l H W V n t I)
    (he : I.Nonempty ∨ e.Clear a l H W V t) :
    ∃ j, (¬e.Clear a l H W V t →
      ∀ z ∈ e.canvas a l H W V t K + ∑ i ∈ I, e.offer a l H n i t δ K,
        dist z (e.pin l t a) ≤ 1) ∧
      m.Tube (e.strength a l t) K P (e.exitSet a l H W V t j)
      (e.state a l t) (e.canvas a l H W V t K + ∑ i ∈ I, e.offer a l H n i t δ K) := by
  obtain ⟨s,h₁,h₂,h₃,h₄,h₅⟩ := e.start_exists a ht hr hh hs ha he
  refine ⟨finish s n I,?_,?_⟩ <;> [intro hn; skip]
  all_goals
    intro z hz
    obtain ⟨u,hu,x,hx,rfl⟩ := mem_add.mp hz
    obtain ⟨b,hb,rfl⟩ := e.canvas_page a hu
    have ht' : t ≤ T := by omega
    have hz' := e.joint a h hs hc ht' h₁ (by omega : s+0 ≤ t)
      (by omega) (by omega : l ≤ H) (fun i hi => by simpa using h₄ i hi)
      (fun i hi => (ha i hi).2) hx
  · rw [(e.relates a hb).2.2 hn,dist_eq_norm,add_sub_cancel_left]
    exact hz'.1.trans ((le_min_iff.mp (h.tiny hc).2).1)
  have hf := finish_ge s n I
  have hf' := finish_le h₂ hs
  obtain ⟨f,hf₁,hf₂,hf₃⟩ := e.reuse a h hc hg hb ht h₁ hf hf'
    (by omega) (by omega) (h₅ _ hb) hz'
  refine ⟨f,hf₁,hf₂,?_,?_⟩
  · have ho := e.peer_osc a (e.relates a hb).1 (by omega : t+P ≤ T)
    apply ((osc_of_close hf₃).add (ho.mono h.tail_osc)).mono
    linarith only [m.apow (4*K)]
  have hz := hf₃ m.z m.hz
  unfold delta at hz
  rw [pin,Anchor,Anchor,dist_comm]
  rw [dist_eq_norm,sub_sub] at hz
  rw [dist_eq_norm]
  exact hz

end Book
end World
end WeakEmbeddings
