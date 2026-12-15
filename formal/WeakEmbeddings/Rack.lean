import WeakEmbeddings.Realize

/-! Recover honest finite packets by selecting one map above each mesh point. -/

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


open AdditiveGrowth
variable {S : Finset F} {Y : Set F} {h : ℝ}

def Capped (m : World E F A) (θ : ℝ) (n P : ℕ) (h : ℝ) : Prop :=
  ∀ {B : ℕ}, m.Packet θ n P B → Real.log B ≤ h*n

lemma Capped.mono (hp : m.Capped θ n P h) (hw : P ≤ W) : m.Capped θ n W h := by
  intro B p
  exact hp ⟨p.many,p.scale,p.band,p.map,p.bounds,fun i => (p.hits i).down hw,
    p.tube,p.apart⟩

lemma cap_of_failure (h₀ : ¬m.Reach θ n h) : ∃ P : ℕ, m.Capped θ n P h := by
  unfold Reach at h₀
  push Not at h₀
  obtain ⟨P,hp⟩ := h₀
  exact ⟨P,fun {B} p => (hp B ⟨p⟩).le⟩

lemma Tube.charge (hT : m.Tube ρ K P m.Y g S) (hb : Band θ ρ m.b)
    (hc : m.Capped θ (4*K) P h) (hs : S.Nonempty) :
    Real.log #(mesh S (m.step K)) ≤ h*(4*K) := by
  let U := mesh S (m.step K)
  obtain ⟨hu,hsep,_⟩ := mesh_spec S (m.step_pos K).le
  let a := (Finset.equivFin U).symm
  have h (i : Fin #U) := hT (a i).val (hu (a i).property)
  choose f hf hh ho hd using h
  have p : Nonempty (m.Packet θ (4*K) P #U) := by
    refine ⟨⟨card_pos.mpr (mesh_ne hs (m.step_pos _).le),ρ,hb,f,hf,hh,?_,?_⟩⟩
    · intro i j
      exact ((ho i).add (ho j).symm).mono (by linarith)
    intro i j hij
    have he := hsep _ (a i).property _ (a j).property
      (fun he => hij (a.injective (Subtype.ext he)))
    unfold step at he
    have h₁ := dist_triangle (a i).val (m.Anchor (f i)) (a j).val
    have h₂ := dist_triangle_right (m.Anchor (f i)) (a j).val (m.Anchor (f j))
    linarith only [he,h₁,h₂,hd i,hd j,m.apow (4*K)]
  obtain ⟨p⟩ := p
  simpa using hc p

lemma Tube.near (hT : m.Tube ρ K P Y g S) (hb : Band θ ρ m.b)
    (hf : m.D/m.b*m.α^P ≤ m.α^(4*K)/128) :
    closeTo S Y ((1/4)*m.step K/16) := by
  intro x hx
  obtain ⟨f,hf',ht,_,hd⟩ := hT x hx
  obtain ⟨u,y,hy,he⟩ := m.depth P m.hz
  obtain ⟨z,hz,hh⟩ := ht (List.ofFn u) List.length_ofFn
  refine ⟨_,hh,(dist_triangle _ (m.Anchor f) _).trans ?_⟩
  have ha : dist (m.Anchor f) (ev f ((word m.φ (List.ofFn u)).act z)) ≤
      m.D/m.b*m.α^P := by
    unfold Anchor
    rw [← he]
    apply (hf'.lip _ _).trans
    rw [Sim.dist_act,m.word_ratio,List.length_ofFn]
    apply (mul_le_mul (hb.top m.bp)
      (mul_le_mul_of_nonneg_left (m.dx _ hy _ hz) (m.apow _).le)
      (mul_nonneg (m.apow _).le dist_nonneg) (one_div_nonneg.mpr m.bp.le)).trans
    exact le_of_eq (by ring)
  unfold step
  linarith only [hd,ha,hf,m.apow (4*K)]

end World
end WeakEmbeddings
