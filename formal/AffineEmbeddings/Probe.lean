import AffineEmbeddings.Panel
import AffineEmbeddings.Oscillation
import AffineEmbeddings.Separation

/-! A finite prefix tests every affine perturbation, regardless of its continuation. -/

noncomputable section
namespace AffineEmbeddings
open Finset
open scoped Classical

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
variable {A : Type*}

namespace Model
variable (m : Model E F A)

lemma depth (n : ℕ) {x : E} (hx : x ∈ m.X) :
    ∃ u : Bits n, ∃ y ∈ m.X, (word m.φ (List.ofFn u)).act y = x := by
  have hh (d : ℕ) (z : E) (hz : z ∈ m.X) :
      ∃ v : List Bool, v.length = d ∧ ∃ y ∈ m.X, (word m.φ v).act y = z := by
    induction d generalizing z with
    | zero => exact ⟨[],rfl,z,hz,Sim.unit_act z⟩
    | succ d ih =>
      obtain ⟨a,w,hw,he⟩ := m.src.cover z hz
      obtain ⟨v,hv,y,hy,he'⟩ := ih w hw
      exact ⟨a::v,by rw [List.length_cons,hv],y,hy,by rw [word_act_cons,he',he]⟩
  obtain ⟨v,hv,y,hy,he⟩ := hh n x hx
  subst n
  exact ⟨v.get,y,hy,by rw [List.ofFn_get,he]⟩

def Tests (d : ℕ) : Prop :=
  ∀ (f g : Emb E F) (r : ℝ), (∀ u : Bits d, ∃ z ∈ m.X,
    dist (ev f ((word m.φ (List.ofFn u)).act z))
         (ev g ((word m.φ (List.ofFn u)).act z)) ≤ r) → m.Near f g (2*r)

variable [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]

def amplification : ℝ := (panel (F:=F) m.X).choose

lemma amp_pos : 0 < m.amplification := (panel (F:=F) m.X).choose_spec.1

lemma variation {f g : Emb E F} {R : ℝ} (hr : 0 ≤ R) (h : m.Near f g R)
    {x y : E} (hx : x ∈ m.X) (hy : y ∈ m.X) :
    dist (delta f g x) (delta f g y) ≤ m.amplification * R * dist x y := by
  rw [dist_eq_norm,delta_sub,dist_eq_norm]
  exact (panel (F:=F) m.X).choose_spec.2 f g _ hr h _ (sub_mem_dir hx hy)

lemma has_test : ∃ d : ℕ, m.Tests d := by
  obtain ⟨d,hd⟩ := exists_pow_lt_of_lt_one
    (div_pos (by norm_num : (0:ℝ)<1) (mul_pos (mul_pos (by norm_num : (0:ℝ)<2)
      m.amp_pos) m.dp)) m.alt
  refine ⟨d,?_⟩
  intro f g r h
  have hf : Continuous (ev f) := by unfold ev; fun_prop
  have hg : Continuous (ev g) := by unfold ev; fun_prop
  obtain ⟨x,hx,hmax⟩ := m.src.cp.exists_isMaxOn m.src.ne (hf.dist hg).continuousOn
  let R := dist (ev f x) (ev g x)
  have hr : 0 ≤ R := dist_nonneg
  have near : m.Near f g R := fun _ hx => hmax hx
  obtain ⟨u,y,hy,he⟩ := m.depth d hx
  obtain ⟨z,hz,hz'⟩ := h u
  let t := (word m.φ (List.ofFn u)).act z
  have ht := m.src.maps_word (List.ofFn u) hz
  have hsmall : dist x t ≤ m.α^d * m.D := by
    rw [← he]
    unfold t
    rw [Sim.dist_act,m.word_ratio,List.length_ofFn]
    exact mul_le_mul_of_nonneg_left (m.dx _ hy _ hz) (m.apow _).le
  have hv := (m.variation hr near ht hx).trans (mul_le_mul_of_nonneg_left
    (show dist t x ≤ m.α^d*m.D from (dist_comm _ _).le.trans hsmall)
    (mul_nonneg m.amp_pos.le hr))
  have hv' : dist (delta f g t) (delta f g x) ≤ R/2 := by
    have hδ := mul_le_mul_of_nonneg_right ((lt_div_iff₀
      (mul_pos (mul_pos (by norm_num) m.amp_pos) m.dp)).mp hd).le hr
    linarith only [hv,hδ]
  have hb : R ≤ r + R/2 := by
    change dist (ev f x) (ev g x) ≤ _
    rw [dist_eq_norm]
    apply (norm_le_norm_add_norm_sub (delta f g t) _).trans
    exact add_le_add (show ‖delta f g t‖ ≤ r by rw [delta,← dist_eq_norm];exact hz')
      (by rw [dist_eq_norm] at hv'; exact hv')
  exact near.mono (by linarith only [hb])

end Model

end AffineEmbeddings
