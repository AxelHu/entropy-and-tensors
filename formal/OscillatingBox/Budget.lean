import OscillatingBox.Power

/-! Finite covers, their union and product costs, and the separation lower bound. -/
noncomputable section
namespace OscillatingBox
open Finset Metric Filter Topology
open scoped Classical NNReal ENNReal

variable {E E' : Type*} [MetricSpace E] [MetricSpace E']
variable {n u v : ℕ} {K L : Set E}

def Budget (n u : ℕ) (K : Set E) : Prop :=
  ∃ C : Finset E, C.card ≤ u ∧ ∀ x ∈ K, ∃ y ∈ C, dist x y ≤ s n

lemma Budget.cost (h : Budget n u K) (h' : u ≤ v) : Budget n v K := by
  obtain ⟨C,hC,k⟩ := h
  exact ⟨C,hC.trans h',k⟩

lemma Budget.restrict (h : Budget n u K) (h' : L ⊆ K) : Budget n u L := by
  obtain ⟨C,hC,k⟩ := h
  exact ⟨C,hC,fun _ hx => k _ (h' hx)⟩

lemma Budget.union (h : Budget n u K) (h' : Budget n v L) :
    Budget n (u+v) (K ∪ L) := by
  obtain ⟨C,hC,k⟩ := h
  obtain ⟨D,hD,l⟩ := h'
  refine ⟨C∪D,(card_union_le _ _).trans (Nat.add_le_add hC hD),?_⟩
  rintro x (hx|hx)
  · obtain ⟨y,hy,he⟩ := k x hx
    exact ⟨y,mem_union_left _ hy,he⟩
  · obtain ⟨y,hy,he⟩ := l x hx
    exact ⟨y,mem_union_right _ hy,he⟩

lemma Budget.prod {H : Set E'} (h : Budget n u K) (h' : Budget n v H) :
    Budget n (u*v) (K ×ˢ H) := by
  obtain ⟨C,hC,k⟩ := h
  obtain ⟨D,hD,l⟩ := h'
  refine ⟨C ×ˢ D,by rw [card_product]; exact Nat.mul_le_mul hC hD,?_⟩
  rintro ⟨x,x'⟩ ⟨hx,hx'⟩
  obtain ⟨y,hy,he⟩ := k x hx
  obtain ⟨y',hy',he'⟩ := l x' hx'
  exact ⟨(y,y'),mem_product.mpr ⟨hy,hy'⟩,max_le he he'⟩

lemma Budget.labels {ι : Type*} [Fintype ι] (f : ι → E)
    (hc : ∀ x ∈ K, ∃ i, dist x (f i) ≤ s n) :
    Budget n (Fintype.card ι) K := by
  refine ⟨univ.image f, card_image_le.trans (le_of_eq card_univ),?_⟩
  intro x hx
  obtain ⟨i,hi⟩ := hc x hx
  exact ⟨f i,mem_image_of_mem _ (mem_univ i),hi⟩

lemma Budget.sum {ι : Type*} (I : Finset ι) (H : ι → Set E) (k : ι → ℕ)
    (hc : ∀ i ∈ I, Budget n (k i) (H i)) :
    Budget n (∑ i ∈ I, k i) (⋃ i ∈ I,H i) := by
  induction I using Finset.induction_on with
  | empty =>
    simp only [sum_empty,notMem_empty,Set.iUnion_of_empty,Set.iUnion_empty]
    exact ⟨∅,le_rfl,by simp⟩
  | @insert i I hi ih =>
    rw [sum_insert hi,Finset.set_biUnion_insert]
    exact (hc i (mem_insert_self _ _)).union
      (ih (fun j hj => hc j (mem_insert_of_mem hj)))

lemma Budget.upper (h : Budget n u K) : externalCoveringNumber (radius n) K ≤ u := by
  obtain ⟨C,hC,k⟩ := h
  have hh : IsCover (radius n) K (C:Set E) := by
    rw [isCover_iff_subset_iUnion_closedBall]
    intro x hx
    obtain ⟨y,hy,he⟩ := k x hx
    exact Set.mem_iUnion.mpr ⟨y,Set.mem_iUnion.mpr ⟨hy,he⟩⟩
  exact hh.externalCoveringNumber_le_encard.trans (by
    rw [Set.encard_coe_eq_coe_finsetCard]; exact_mod_cast hC)

lemma pack_lower {ι : Type*} [Fintype ι] (f : ι → E)
    (hm : ∀ i, f i ∈ K) (hs : ∀ i j, i ≠ j → 2*s n < dist (f i) (f j)) :
    (Fintype.card ι:ℕ∞) ≤ externalCoveringNumber (radius n) K := by
  refine le_iInf₂ fun C hC => ?_
  rw [isCover_iff_subset_iUnion_closedBall] at hC
  have h : ∀ i, ∃ x ∈ C, dist (f i) x ≤ s n := by
    intro i
    obtain ⟨x,hx⟩ := Set.mem_iUnion.mp (hC (hm i))
    obtain ⟨hx',hle⟩ := Set.mem_iUnion.mp hx
    exact ⟨x,hx',hle⟩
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

end OscillatingBox
