import WeakEmbeddings.Rack
import WeakEmbeddings.Porous
import WeakEmbeddings.Sweep

/-! A fixed additive-growth price valid for all similarity pullbacks, without any loss depending on the scale or the number of summands. -/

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

open AdditiveGrowth
open scoped Pointwise
variable {h b C : ℝ} {S : Finset F} {I : Finset ℕ} {X : Set F}


def Price (m : World E F A) (b C : ℝ) : Prop :=
  ∀ {K : ℕ} (I : Finset ℕ) (A : ℕ → Finset F) (B : Finset F) (Y : Set F),
    (Y = m.Y ∨ ∃ q : Sim F, Y = q.act ⁻¹' m.Y) →
    B.Nonempty → (∀ i ∈ I, (A i).Nonempty) → separated B (m.step K) →
    (∀ i ∈ I, separated (A i) (m.step K)) →
    closeTo (B + ∑ i ∈ I, A i) Y ((1/4)*m.step K/16) →
    Real.log #B + b * ∑ i ∈ I, Real.log #(A i) ≤
      Real.log #(mesh (B + ∑ i ∈ I, A i) (m.step K)) + C

lemma pricing [Fintype A] [FiniteDimensional ℝ F] (m : World E F A) :
    ∃ b > (0:ℝ), ∃ C ≥ (0:ℝ), m.Price b C := by
  obtain ⟨a,ha⟩ := m.clusters.avoids m.dst m.noSegment
  obtain ⟨b,hb,C,hc⟩ := uniform_many (E:=F) a (show (0:ℝ)<1/4 by norm_num)
  refine ⟨b,hb,max 0 C,le_max_left _ _,?_⟩
  intro K I A B Y h hn hn' hs hs' hh
  have hy : avoids Y a (1/4) := by
    rcases h with rfl|⟨q,rfl⟩
    · exact ha
    exact avoids_back ha q
  apply le_trans _ (add_le_add le_rfl (le_max_right _ _))
  exact hc I A B _ Y _ (m.step_pos K) hn hn' hs hs' hy hh
    (mesh_spec _ (m.step_pos K).le).2.2

lemma fallback [FiniteDimensional ℝ F] (m : World E F A)
    (hs : S.Nonempty) {z : F} (h : ∀ y ∈ S, dist y z ≤ 1) (K : ℕ) :
    Real.log #(mesh S (m.step K)) ≤ (4*(K:ℝ)+1)*m.allowance := by
  have hm := mesh_spec S (m.step_pos K).le
  have hr := m.D1.trans m.Db
  rw [show (4:ℝ)*K = ((4*K:ℕ):ℝ) by simp]
  apply m.allowed (mesh_ne hs (m.step_pos K).le) id zero_lt_one
  · intro x hx y hy
    apply (dist_triangle_right _ _ z).trans
    rw [id,id,width]
    linarith only [h _ (hm.1 hx),h _ (hm.1 hy),hr]
  intro x hx y hy hne
  exact le_trans (by unfold step;linarith only [m.apow (4*K)]) (hm.2.1 _ hx _ hy hne)

namespace Book
variable (e : m.Book θ T B) (a : Page B T)
variable {J U V : ℕ} [FiniteDimensional ℝ F]

def rent (l H W V t K : ℕ) (h C : ℝ) :=
  h*(4*(K:ℝ)) + C + (4*(K:ℝ)+1)*m.allowance*pulse (¬e.Clear a l H W V t)

lemma charge (h₀ : 0 ≤ h) (hc : m.Capped (θ*m.α^l) (4*K) P h)
    (hb : Band (θ*m.α^l) ρ m.b) (hS : S.Nonempty)
    (hbad : ¬e.Clear a l H W V t → ∀ z ∈ S, dist z (e.pin l t a) ≤ 1)
    (hT : m.Tube ρ K P (e.exitSet a l H W V t j) (e.state a l t) S) :
    Real.log #(mesh S (m.step K)) + C ≤ e.rent a l H W V t K h C := by
  rw [rent,pulse]
  split
  · rename_i hn
    rw [mul_one]
    linarith only [fallback m hS (hbad hn) K,
      mul_nonneg h₀ (show (0:ℝ) ≤ 4*K by positivity)]
  rename_i hn
  rw [exitSet,if_pos (not_not.mp hn)] at hT
  rw [mul_zero,add_zero]
  exact add_le_add (hT.charge hb hc hS) le_rfl

end Book
end World
end WeakEmbeddings
