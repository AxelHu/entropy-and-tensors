import WeakEmbeddings.Growth

/-! An actual affine image gives arbitrarily long passable books already at zero rate. -/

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

variable {f : Emb E F}

lemma base (ht : 0 < θ) (hs : θ ≤ 1) (hc : m.Bounds θ f)
    (hf : Set.MapsTo (ev f) m.X m.Y) : m.Growth θ 0 := by
  intro R
  refine ⟨R+1,by omega,?_⟩
  intro W
  have hband : Band θ θ m.b := ⟨ht,hs,le_rfl,
    (le_div_iff₀ m.bp).mpr (mul_le_of_le_one_right ht.le m.blt.le)⟩
  refine ⟨1,⟨⟨by decide,θ,hband,fun _ => f,fun _ => hc,?_,?_,?_⟩⟩,by simp⟩
  · exact fun _ u _ => ⟨m.z,m.hz,hf (m.src.maps_word u m.hz)⟩
  · intro _ _ x _ y _
    simp only [delta,sub_self,dist_self]
    exact div_nonneg (m.apow _).le (by norm_num)
  · intro a b hab
    exact (hab (Subsingleton.elim a b)).elim

lemma start [FiniteDimensional ℝ E] (hr : 0 < ρ) (h : m.Bounds ρ f)
    (hf : Set.MapsTo (ev f) m.X m.Y) :
    ∃ θ > (0 : ℝ), m.Growth θ 0 := by
  obtain ⟨k,hk⟩ := exists_pow_lt_of_lt_one (one_div_pos.mpr hr) m.alt
  let p := word m.φ (List.replicate k true)
  have hp : Set.MapsTo p.act m.X m.X := m.src.maps_word _
  have ht : p.r*ρ ≤ 1 := by
    unfold p
    rw [m.word_ratio,List.length_replicate]
    exact ((lt_div_iff₀ hr).mp hk).le
  refine ⟨p.r*ρ,mul_pos p.pos hr,base (f:=push p (Sim.unit F) f)
    (mul_pos p.pos hr) ht ⟨?_,?_⟩ ?_⟩
  · intro x
    rw [norm_push_linear]
    simp only [Sim.unit_r,inv_one,one_mul]
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (by simpa using h.upper (p.U x)) p.pos.le
  · apply le_trans _ (sizeOn_push hp (Sim.unit F) f)
    simp only [Sim.unit_r,inv_one,one_mul]
    rw [mul_left_comm]
    exact mul_le_mul_of_nonneg_left h.lower p.pos.le
  · intro x hx
    simpa only [ev_push,Sim.unit_back] using hf (hp hx)

end World
end WeakEmbeddings
