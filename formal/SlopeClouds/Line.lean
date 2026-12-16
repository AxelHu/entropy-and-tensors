import SlopeClouds.Digits

noncomputable section
namespace SlopeClouds
open Finset Metric Filter Topology
open scoped Classical NNReal ENNReal

def N (K : Set ℝ) (r : ℝ) : ℕ := (externalCoveringNumber r.toNNReal K).toNat

variable {K : Set ℝ} {t r : ℝ}

lemma labels {ι : Type*} [Fintype ι] (f : ι → ℝ)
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

lemma pack_lower (hr : 0 ≤ r) {ι : Type*} [Fintype ι] (f : ι → ℝ)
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


lemma separated_points {n : ℕ} (hn : n ≤ N K r) :
    ∃ f : Fin n → ℝ, (∀ i, f i ∈ K) ∧ ∀ i j, i ≠ j → r < dist (f i) (f j) := by
  induction n with
  | zero =>
    exact ⟨Fin.elim0,fun i => Fin.elim0 i,fun i => Fin.elim0 i⟩
  | succ n ih =>
    obtain ⟨f,hf,hp⟩ := ih ((Nat.le_succ n).trans hn)
    have h : ∃ x ∈ K, ∀ i, r < dist x (f i) := by
      by_contra! hc
      have hu := ENat.toNat_le_toNat (labels f hc) (ENat.coe_ne_top _)
      rw [Fintype.card_fin,ENat.toNat_coe] at hu
      exact (Nat.not_succ_le_self n) (hn.trans hu)
    obtain ⟨x,hx,hx'⟩ := h
    refine ⟨Fin.cons x f,?_,?_⟩
    · intro i
      cases i using Fin.cases with
      | zero => simpa using hx
      | succ i => simpa using hf i
    · intro i j he
      cases i using Fin.cases <;> cases j using Fin.cases <;>
        simp only [Fin.cons_zero,Fin.cons_succ] <;> simp at he
      · apply hx'
      · rw [dist_comm]; apply hx'
      · exact hp _ _ he

lemma grid_coord {x y R r : ℝ} (h : |y-x| ≤ R) (hr : 0 < r) :
    ∃ j : Fin (⌊4*R/r⌋₊+1), |y-(x-R+j.val*(r/2))| ≤ r/2 := by
  obtain ⟨hl,hu⟩ := abs_le.mp h
  let t := (y-x+R)/(r/2)
  have he : 0 ≤ t := div_nonneg (by linarith) (by linarith)
  have ht : t ≤ 4*R/r := by
    rw [show t = (2*(y-x+R))/r by unfold t; ring]
    exact div_le_div_of_nonneg_right (by linarith) hr.le
  refine ⟨⟨⌊t⌋₊,Nat.lt_succ_of_le (Nat.floor_mono ht)⟩,?_⟩
  have h₀ := (le_div_iff₀ (by linarith : 0 < r/2)).mp (Nat.floor_le he)
  have h₁ := (div_lt_iff₀ (by linarith : 0 < r/2)).mp (Nat.lt_floor_add_one t)
  change |y-(x-R+↑⌊t⌋₊*(r/2))| ≤ r/2
  change (⌊t⌋₊:ℝ)*(r/2) ≤ y-x+R at h₀
  apply abs_le.mpr
  constructor <;> linarith

lemma grid (x : ℝ) (K : Set ℝ) {R r : ℝ} (hr : 0 < r) :
    externalCoveringNumber r.toNNReal (K ∩ closedBall x R) ≤
      (↑(⌊4*R/r⌋₊+1):ℕ∞) := by
  let f : Fin (⌊4*R/r⌋₊+1) → ℝ := fun j => x-R+j.val*(r/2)
  suffices externalCoveringNumber r.toNNReal (K ∩ closedBall x R) ≤
      Fintype.card (Fin (⌊4*R/r⌋₊+1)) by simpa using this
  apply labels f
  rintro y ⟨_,hy⟩
  have h := mem_closedBall.mp hy
  rw [Real.dist_eq] at h
  obtain ⟨i,hi⟩ := grid_coord h hr
  exact ⟨i,by rw [Real.dist_eq]; exact hi.trans (by linarith)⟩

lemma ambient (x : ℝ) (K : Set ℝ) {R r : ℝ} (hr : 0 < r) (h : r ≤ R) :
    (N (K ∩ closedBall x R) r:ℝ) ≤ 5*(R/r) := by
  have h₀ : N (K ∩ closedBall x R) r ≤ ⌊4*R/r⌋₊+1 := by
    simpa [N] using ENat.toNat_le_toNat (grid (R:=R) x K hr) (ENat.coe_ne_top _)
  have ha := Nat.floor_le (by have : 0 < R := hr.trans_le h; positivity : 0 ≤ 4*R/r)
  have hb := Nat.cast_le (α:=ℝ) |>.mpr h₀
  rw [Nat.cast_add,Nat.cast_one] at hb
  linarith [show 1 ≤ R/r from (one_le_div hr).mpr h,
    show 4*R/r = 4*(R/r) by ring]

lemma pack_N {x R : ℝ} (hr : 0 < r) {ι : Type*} [Fintype ι] (f : ι → ℝ)
    (hm : ∀ i, f i ∈ K ∩ closedBall x R) (hs : ∀ i j, i ≠ j → 2*r < dist (f i) (f j)) :
    (Fintype.card ι:ℝ) ≤ (N (K ∩ closedBall x R) r:ℝ) := by
  have he := ne_top_of_le_ne_top (ENat.coe_ne_top _) (grid (R:=R) x K hr)
  have hc := ENat.toNat_le_toNat (pack_lower hr.le f hm hs) he
  rw [ENat.toNat_coe] at hc
  exact_mod_cast hc

end SlopeClouds
