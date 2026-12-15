import WeakEmbeddings.History
import WeakEmbeddings.Faces

/-! Readout prices on both sides of the terminal flag. -/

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

local instance (priority := high) pProdDec {X Y : Type*} : DecidableEq (X × Y) :=
  fun _ _ => Classical.propDecidable _

open AdditiveGrowth
variable {L N M : ℕ} [Fintype A]

lemma price_short (ht : t+N ≤ T) (l H W L : ℕ) :
    reveal univ (e.ticket l H W L t) (e.history l (t+N)) a ≤ m.textRate*(N+1) := by
  let Z := fibre univ (e.ticket l H W L t) (e.ticket l H W L t a)
  let f := fun v => (a.2,(e.node a l t).chain (word m.ψ v))
  have h : Z.image (e.history l (t+N)) ⊆ (short A (m.delay*N)).image f := by
    intro y hy
    obtain ⟨b,hb,rfl⟩ := mem_image.mp hy
    have hh : e.history l t b = e.history l t a := congrArg Prod.fst (mem_filter.mp hb).2
    obtain ⟨hw,hq⟩ := (e.equiv_history a).mp hh
    obtain ⟨v,hv,he⟩ := e.short_flow b (by omega : 0 ≤ t-l)
      (by omega : t-l ≤ t+N-l) (by omega : t+N-l ≤ T) (by omega : t+N-l-(t-l) ≤ N)
    refine mem_image.mpr ⟨v,hv,Prod.ext hw.symm ?_⟩
    change (e.node a l t).chain (word m.ψ v) = e.node b l (t+N)
    rw [← hq,he]
    exact chain_part _ _
  apply le_trans _ (short_price m N)
  exact Real.log_le_log (real_card_pos
    ((show Z.Nonempty from ⟨a,in_class (mem_univ _) _⟩).image _))
      (Nat.cast_le.mpr ((card_le_card h).trans card_image_le))

def toll (l H W L t K : ℕ) :=
  Real.log #(e.canvas a l H W L t K) +
    m.textRate*((4:ℝ)*K+1)*pulse (¬e.Clear a l H W L t)

lemma initial_bound (hp : 0 < M) (hM : ClusterAt m.ψ m.Y m.width M)
    (ht : t+4*K ≤ T) (l H W L : ℕ) :
    reveal univ (e.ticket l H W L t) (e.history l (t+4*K)) a ≤
      e.toll a l H W L t K + Real.log M := by
  unfold toll
  by_cases h : e.Clear a l H W L t
  · rw [pulse,if_neg (not_not.mpr h),mul_zero,add_zero]
    exact e.price_good a hM hp h ht
  rw [pulse,if_pos h,mul_one]
  have ha := e.price_short a ht l H W L
  push_cast at ha
  exact ha.trans (le_add_of_le_of_nonneg
    (le_add_of_nonneg_left (Real.log_nonneg
      (by exact_mod_cast card_pos.mpr (e.canvas_ne _ _ _ _ _ _ _))))
      (Real.log_nonneg (by exact_mod_cast hp)))

lemma infoAt_le (hp : 0 < M) (hM : ClusterAt m.ψ m.Y m.width M)
    (ht : t+4*K ≤ T) (l H W L : ℕ) :
    e.infoAt l (t+4*K) - e.infoAt l t ≤
      av univ (fun a => e.toll a l H W L t K) + (Real.log 2 + Real.log M) := by
  have h₁ := (entropy_diff_le_reveal (pages e) (e.history l t)
    (e.ticket l H W L t)).trans (av_bound (pages e) (fun a _ => e.fee a l H W L t))
  have h₂ := (entropy_diff_le_reveal (pages e) (e.ticket l H W L t)
    (e.history l (t+4*K))).trans (av_le (fun a _ => e.initial_bound a hp hM ht l H W L))
  rw [av_add,av_const (pages e)] at h₂
  unfold infoAt
  linarith only [h₁,h₂]

end Book
end World
end WeakEmbeddings
