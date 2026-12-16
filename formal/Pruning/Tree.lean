import Pruning.Graft

/-! A pruned tree is specified by a list of digits, in order from the root. -/
open Finset
namespace Pruning
set_option maxHeartbeats 1200000

open scoped Classical
variable {I X : Type} [Fintype I] [Fintype X]

def width (k : ℕ) : List (X → I) → (X → ℝ) → Prop
  | [], _ => True
  | d :: ds, μ => #(alive (weights d μ)) ≤ k ∧ ∀ i, width k ds (cut d μ i)

theorem width_mono {k : ℕ} {D : List (X → I)} {μ ν : X → ℝ} (h : width k D μ)
    (hp : ∀ x, 0 ≤ μ x) (hs : Good μ ν) : width k D ν := by
  induction D generalizing μ ν with
  | nil => trivial
  | cons d ds ih =>
    rw [width] at h ⊢
    constructor
    · refine le_trans (card_le_card ?_) h.1
      intro i hi
      exact mem_filter.mpr ⟨mem_univ _,weights_mono d hp hs (mem_filter.mp hi).2⟩
    · intro i
      apply ih (h.2 i) (cut_pos hp i)
      intro x
      refine ⟨cut_pos (fun y => (hs y).1) i x,?_⟩
      by_cases e : d x = i
      · simpa only [cut,e,if_true] using (hs x).2
      · simp [cut,e]

theorem width_pack {k : ℕ} {D : List (X → I)} {d : X → I} {μ : X → ℝ}
    (hp : ∀ x, 0 ≤ μ x) {v : I → X → ℝ} {g : I → ℝ}
    (hg : ∀ i, 0 ≤ g i) (hv : ∀ i, Good (cut d μ i) (v i))
    (hw : ∀ i, width k D (v i))
    (hs : #(univ.filter fun i => weights d μ i ≠ 0 ∧ g i ≠ 0) ≤ k) :
    width k (d::D) (pack d g v) := by
  rw [width]
  constructor
  · refine le_trans (card_le_card ?_) hs
    intro i hi
    have he := (mem_filter.mp hi).2
    refine mem_filter.mpr ⟨mem_univ _,(weights_mono d hp (pack_good hg hv) he).ne',?_⟩
    intro hz
    simp [weights,mass,cut_pack g hv,hz] at he
  · intro i
    apply width_mono (hw i) (fun x => (hv i x).1)
    intro x
    rw [cut_pack g hv i x]
    exact ⟨mul_nonneg (hg i) (hv i x).1,fun hx => by rw [hx,mul_zero]⟩

theorem one_tree {b k : ℕ} {a : ℝ} (ha : 0 < a) (hu : a < 1)
    (hk : (b:ℝ)^a ≤ k) (D : List (X → I)) {μ : X → ℝ}
    (hp : ∀ x, 0 ≤ μ x) (hw : width b D μ) :
    ∃ L : Mix (X → ℝ), Kernel a μ L ∧ L.all (width k D) := by
  induction D generalizing μ with
  | nil => exact ⟨.sure μ,sure_kernel hp ha hu,True.intro⟩
  | cons d ds ih =>
    rw [width] at hw
    have hb := (Real.rpow_le_rpow (show (0:ℝ) ≤ #(alive (weights d μ)) by positivity)
      (show (#(alive (weights d μ)):ℝ) ≤ b by exact_mod_cast hw.1) ha.le).trans hk
    obtain ⟨G,hg,g1,g2,g3⟩ := branch ha hu (weights d μ) (fun i =>
      mass_pos (cut_pos hp i) univ) hb
    choose V kv wv using fun i => ih (cut_pos hp i) (hw.2 i)
    obtain ⟨R,hr,r1,r2⟩ := Mix.independent μ
      (fun i ν => Good (cut d μ i) ν ∧ width k ds ν) V
      (fun i => Mix.join (kv i).good (wv i))
    have hr' := Mix.mono hr (Q:=fun v => ∀ i, Good (cut d μ i) (v i))
      (fun _ h i => (h i).1)
    have hg' := Mix.mono hg (Q:=fun g => ∀ i, 0 ≤ g i) (fun _ h => h.1)
    rw [show (∑ i, weights d μ i) = mass μ univ from mass_cut d μ univ] at g3
    exact ⟨graft d G R,graft_kernel hp ha hu hg' g1 g2 g3 kv hr' r1 r2,
      Mix.comp hg fun _ h => Mix.change hr fun _ v =>
        width_pack hp h.1 (fun i => (v i).1) (fun i => (v i).2) h.2⟩

end Pruning
