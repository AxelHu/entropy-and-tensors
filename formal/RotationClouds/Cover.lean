import RotationClouds.Attractor

/-! Euclidean packing and cover counts for the three-map system. -/
noncomputable section
namespace RotationClouds
open Finset Metric Filter Topology
open scoped Classical NNReal ENNReal

def N (K : Set Space) (r : ℝ) : ℕ := (externalCoveringNumber r.toNNReal K).toNat

variable {K : Set Space} {t r : ℝ}

lemma labels {ι : Type*} [Fintype ι] (f : ι → Space)
    (h : ∀ x ∈ K, ∃ i, dist x (f i) ≤ r) :
    externalCoveringNumber r.toNNReal K ≤ Fintype.card ι := by
  have hh : IsCover r.toNNReal K (Set.range f) := by
    rw [isCover_iff_subset_iUnion_closedBall]
    intro x hx
    obtain ⟨i,hi⟩ := h x hx
    exact Set.mem_iUnion.mpr ⟨f i,Set.mem_iUnion.mpr ⟨⟨i,rfl⟩,
      mem_closedBall.mpr (hi.trans (Real.le_coe_toNNReal r))⟩⟩
  exact hh.externalCoveringNumber_le_encard.trans (by
    rw [← ENat.card_eq_coe_fintype_card]
    simpa using Set.encard_image_le f Set.univ)

lemma pack_lower (hr : 0 ≤ r) {ι : Type*} [Fintype ι] (f : ι → Space)
    (hm : ∀ i, f i ∈ K) (hs : ∀ i j, i ≠ j → 2*r < dist (f i) (f j)) :
    (Fintype.card ι:ℕ∞) ≤ externalCoveringNumber r.toNNReal K := by
  refine le_iInf₂ fun C hC => ?_
  rw [isCover_iff_subset_iUnion_closedBall] at hC
  have h : ∀ i, ∃ x ∈ C, dist (f i) x ≤ r := by
    intro i
    obtain ⟨x,hx⟩ := Set.mem_iUnion.mp (hC (hm i))
    obtain ⟨hx',hle⟩ := Set.mem_iUnion.mp hx
    exact ⟨x,hx', by simpa [mem_closedBall,Real.coe_toNNReal _ hr] using hle⟩
  choose g hg hd using h
  have hi : Function.Injective g := by
    intro i j hij
    by_contra hn
    have h' := dist_triangle_right (f i) (f j) (g i)
    have h'' := hd i
    rw [hij] at h' h''
    linarith [hd j, hs i j hn]
  rw [← ENat.card_eq_coe_fintype_card]
  exact hi.encard_range.trans (Set.encard_le_encard (Set.range_subset_iff.mpr hg))


lemma centers (h : 0 < t) (hf : Fixed (F t) K) (hb : K ⊆ closedBall 0 1) (n : ℕ) :
    ∃ C : Finset Space, C.card ≤ 3^n ∧ ∀ x ∈ K, ∃ y ∈ C, dist x y ≤ t^n := by
  induction n with
  | zero =>
    refine ⟨{0},by simp,fun x hx => ⟨0,by simp,?_⟩⟩
    simpa using mem_closedBall.mp (hb hx)
  | succ n ih =>
    obtain ⟨C,hC,hx⟩ := ih
    let P := (univ : Finset Letter) ×ˢ C
    let f : Letter × Space → Space := fun (i,y) => F t i y
    refine ⟨P.image f, card_image_le.trans ?_,?_⟩
    · rw [show P.card = 3 * C.card by simp [P,Letter],pow_succ']
      exact Nat.mul_le_mul_left 3 hC
    intro x hx'
    obtain ⟨i,y,hy,rfl⟩ := hf.peel hx'
    obtain ⟨z,hz,he⟩ := hx y hy
    refine ⟨f (i,z),mem_image_of_mem _ (mem_product.mpr ⟨mem_univ _,hz⟩),?_⟩
    change dist (F t i y) (F t i z) ≤ _
    rw [sim h,pow_succ']
    exact mul_le_mul_of_nonneg_left he h.le

lemma upper_count (h : 0 < t) (hf : Fixed (F t) K) (hb : K ⊆ closedBall 0 1)
    {n : ℕ} (hn : t^n ≤ r) : externalCoveringNumber r.toNNReal K ≤ ((3^n : ℕ):ℕ∞) := by
  obtain ⟨C,hC,hx⟩ := centers h hf hb n
  refine (labels (K:=K) (r:=r) (fun i : C => (i:Space)) ?_).trans ?_
  · intro x hx'
    obtain ⟨y,hy,he⟩ := hx _ hx'
    exact ⟨⟨y,hy⟩,he.trans hn⟩
  · simpa using (show (C.card:ℕ∞) ≤ (↑(3^n:ℕ):ℕ∞) by exact_mod_cast hC)

lemma crossed (h : 0 < t) (h' : t < 1) (hr : 0 < r) : ∃ n : ℕ, t^n ≤ r := by
  obtain ⟨n,hn⟩ := ((tendsto_pow_atTop_nhds_zero_of_lt_one h.le h').eventually
     (gt_mem_nhds hr)).exists
  exact ⟨n,hn.le⟩

lemma finite_cover (h : 0 < t) (h' : t < 1)
    (hf : Fixed (F t) K) (hb : K ⊆ closedBall 0 1)
    (hr : 0 < r) : externalCoveringNumber r.toNNReal K ≠ ⊤ := by
  obtain ⟨n,hn⟩ := crossed h h' hr
  exact ne_top_of_le_ne_top (by simp) (upper_count h hf hb hn)

end RotationClouds
