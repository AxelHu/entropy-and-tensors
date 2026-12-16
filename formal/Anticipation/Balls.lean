import Anticipation.Scale

/-! Compact support and the geometry of finite coverings. -/
open Finset
namespace Anticipation
set_option maxHeartbeats 1200000

open Filter Topology Metric
noncomputable section

theorem continuous_point : Continuous point := by
  rw [continuous_iff_continuousAt]
  intro x
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  obtain ⟨m,hm⟩ := (scale_null.eventually (gt_mem_nhds hε)).exists
  have ev (i : ℕ) : ∀ᶠ y : Stream in 𝓝 x, pixel y i = pixel x i := by
    have hv : ∀ᶠ y : Stream in 𝓝 x, ∀ j ∈ range (start (atBlock i+1)), y j = x j := by
      rw [Filter.eventually_all_finset]
      intro j _
      exact (continuous_apply j).continuousAt
        ((isOpen_discrete ({x j} : Set Bool)).mem_nhds (Set.mem_singleton _))
    exact hv.mono fun _ h => depends (atBlock_mem i) (fun j hj => h j (mem_range.mpr hj.2))
  have hv : ∀ᶠ y : Stream in 𝓝 x, ∀ i ∈ range m, pixel y i = pixel x i :=
    (Filter.eventually_all_finset _).mpr (fun i _ => ev i)
  exact hv.mono fun _ h => lt_of_le_of_lt (close (n := m) fun i hi => h i (mem_range.mpr hi)) hm

theorem compact_K : IsCompact K := isCompact_range continuous_point
theorem in_K (x : Stream) : point x ∈ K := ⟨x,rfl⟩
theorem inhabited_K : K.Nonempty := ⟨_,in_K (fun _ => false)⟩

def tube (x : Stream) (n : ℕ) := K ∩ closedBall (point x) (scale n)

theorem member {x z : Stream} {n : ℕ} : point z ∈ tube x n ↔ Same z x n := by
  constructor
  · intro h
    by_contra u
    have hh := mem_closedBall.mp h.2
    linarith [apart u,scale_pos n]
  · intro h
    exact ⟨in_K z,mem_closedBall.mpr (close h)⟩

theorem in_tube {x : Stream} {z : ℝ} {n : ℕ} (h : z ∈ tube x n) :
    ∃ w, z = point w ∧ Same w x n := by
  obtain ⟨w,hw⟩ := h.1
  exact ⟨w,hw.symm,member.mp (hw.symm ▸ h)⟩

theorem tube_sub {x z : Stream} {n m : ℕ} (h : Same z x n) (u : n ≤ m) :
    tube z m ⊆ tube x n := by
  intro p hp
  obtain ⟨w,rfl,gw⟩ := in_tube hp
  exact member.mpr ((gw.weaken u).trans h)

theorem tube_disjoint {x y : Stream} {n : ℕ} (h : ¬Same x y n) :
    Disjoint (tube x n) (tube y n) := by
  rw [Set.disjoint_left]
  intro p px py
  obtain ⟨w,rfl,gw⟩ := in_tube px
  exact h (gw.symm.trans (member.mp py))

def Covers (F : Set ℝ) (r : ℝ) (S : Finset ℝ) :=
  ∀ p ∈ F, ∃ y ∈ S, dist p y ≤ r

theorem covering (a b : ℕ) (x : Stream) {R r : ℝ} (hR : R ≤ scale a) (hr : scale b ≤ r) :
    ∃ S : Finset ℝ, Covers (K ∩ closedBall (point x) R) r S ∧
      S.card ≤ 2^(b-a+cost (b-a)) := by
  classical
  obtain ⟨F,hf,_,hm⟩ := cylinders_upper a b x
  refine ⟨F.image point,?_,card_image_le.trans hf⟩
  intro p hp
  obtain ⟨w,rfl,gw⟩ := in_tube (x := x) (n := a) (z := p)
    ⟨hp.1,closedBall_subset_closedBall hR hp.2⟩
  obtain ⟨v,hv,g⟩ := hm w gw
  exact ⟨point v,mem_image_of_mem _ hv,(close g).trans hr⟩

theorem packing (a b : ℕ) (x : Stream) {R r : ℝ} (hR : scale a ≤ R) (hr : r ≤ scale b)
    {S : Finset ℝ} (h : Covers (K ∩ closedBall (point x) R) r S) :
    2^(b-a-cost (b-a)) ≤ S.card := by
  classical
  obtain ⟨F,hf,hv,ha⟩ := cylinders_lower a b x
  have hn (v : F) : ∃ y ∈ S, dist (point v) y ≤ r :=
    h _ ⟨in_K v,mem_closedBall.mpr ((close (hv _ v.property)).trans hR)⟩
  choose f hh using hn
  have hinj : Function.Injective f := by
    intro u v g
    apply Subtype.ext
    apply ha u u.property v v.property
    by_contra hp
    have h1 := (hh u).2
    rw [g] at h1
    linarith [apart hp,(hh v).2,dist_triangle_right (point u) (point v) (f v)]
  have l : F.card ≤ S.card := by
    have hg : univ.image f ⊆ S := by
      intro p hp
      obtain ⟨v,_,rfl⟩ := mem_image.mp hp
      exact (hh v).1
    simpa only [card_image_of_injective _ hinj,card_univ,Fintype.card_coe] using card_le_card hg
  rw [hf] at l
  exact (Nat.pow_le_pow_right (by decide) (free_count a b)).trans l

end

end Anticipation
