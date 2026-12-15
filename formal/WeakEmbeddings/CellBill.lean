import WeakEmbeddings.Observation
import AffineEmbeddings.Sweep

/-! Transfer the information gain to actual pages by the posterior lower bound. -/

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

lemma in_cell_min (ha : e.Live a l H W n i) (δ : ℝ) (K : ℕ) (hw : n+d ≤ W) (hd : d ≤ z) :
    av (e.desk a l i H n).U ((e.desk a l i H n).minimum δ z K d) ≤
      4 * av (e.cell a i H) (fun ω => e.amount (a.1,ω) l H W n i δ K z) := by
  apply Ready.partial ha.1.2.2.2 hw ha.1.2.1 ha.2
    (fun _ => e.amount_nn _ _ _ _ _ _ _ _ _) (fun u j => Desk.low_nn _ _ _ _ _)
  intro y hy hu
  have he := (e.same_key a).mpr hy
  have he' := e.same_desk a he ha.1.2.2.1 (show i ≤ T by have := ha.1.2.1;omega) n
  have hu' : e.Uses (a.1,y) l H W n i := ⟨e.same_live a he ha,by rw [he'];exact hu⟩
  have hh := e.pays_low _ hu' δ K hd
  rw [vault,he'] at hh
  exact hh

lemma per_age (ha : e.Live a l H W n i) (δ : ℝ) (hw : n+d ≤ W)
    (hd : m.Tests d) (hk : m.Accurate K) (hz : d ≤ z) :
    (e.desk a l i H n).load δ (z+2*K) - (e.desk a l i H n).load δ (z+K) ≤
      ((2:ℝ)^d*4) * av (e.cell a i H) (fun ω => e.amount (a.1,ω) l H W n i δ K z) := by
  rw [mul_assoc]
  exact ((e.desk a l i H n).joint_av δ z hd hk ha.2.ne).trans
    (mul_le_mul_of_nonneg_left (e.in_cell_min a ha _ _ hw hz) (by positivity))

def wages (l H W n i : ℕ) (δ : ℝ) (K R J : ℕ) :=
  ∑ j ∈ range J, e.amount a l H W n i δ K (R+j)

lemma wages_nn (l H W n i : ℕ) (δ : ℝ) (K R J : ℕ) :
    0 ≤ e.wages a l H W n i δ K R J :=
  sum_nonneg (fun _ _ => e.amount_nn _ _ _ _ _ _ _ _ _)

lemma ages (ha : e.Live a l H W n i) (δ : ℝ) (hw : n+d ≤ W)
    (hd : m.Tests d) (hk : m.Accurate K) (hr : d ≤ R) (J : ℕ) :
    (∑ k ∈ range K, ((e.desk a l i H n).load δ (R+(J+k)+K) -
      (e.desk a l i H n).load δ (R+k+K))) ≤
      ((2:ℝ)^d*4) * av (e.cell a i H) (fun ω => e.wages (a.1,ω) l H W n i δ K R J) := by
  rw [← Model.telescope (fun x => (e.desk a l i H n).load δ (R+x+K)) J K]
  unfold wages
  rw [av_sum,mul_sum]
  apply sum_le_sum
  intro j _
  rw [show R+(j+K)+K = R+j+2*K by omega]
  exact e.per_age a ha δ hw hd hk (by omega)

end Book
end World
end WeakEmbeddings
