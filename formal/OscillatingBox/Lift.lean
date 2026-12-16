import OscillatingBox.Packing
import OscillatingBox.Budget

/-! Packing lifts, uniform covers, and the cost of recording the third coordinate. -/
noncomputable section
namespace OscillatingBox
open Finset Metric Filter Topology
open scoped Classical NNReal ENNReal

lemma lower_plane {t : ℝ} {r p : ℕ} (h : Near t r p) {K : Set Plane}
    (hf : Fixed (F t) K) (h0 : (0,0) ∈ K) :
    ((2^(4*r):ℕ):ℕ∞) ≤ externalCoveringNumber (radius (3*r+4)) K := by
  rw [← card_index]
  exact pack_lower _ (pts_mem hf h0 r) (pts_sep h)

lemma lower_space {t : ℝ} {r p : ℕ} (h : Near t r p) {L : Set Space}
    (hf : Fixed (G t) L) (h0 : ((0,0),0) ∈ L) :
    ((2^(4*r):ℕ):ℕ∞) ≤ externalCoveringNumber (radius (3*r+4)) L := by
  have hm := pts_mem (fixed_plane hf) (Set.mem_image_of_mem Prod.fst h0) r
  choose f hL he using hm
  rw [← card_index]
  refine pack_lower f hL fun i j hij => (pts_sep h i j hij).trans_le ?_
  rw [←he i,←he j,Prod.dist_eq (x:=f i)]
  exact le_max_left _ _

variable {E : Type*} [MetricSpace E] {K : Set E}

lemma Budget.image {n m u : ℕ} {f : E → E}
    (hh : ∀ x y, dist (f x) (f y) ≤ dist x y * s m) (h : Budget n u K) :
    Budget (n+m) u (f '' K) := by
  obtain ⟨C,hC,hx⟩ := h
  refine ⟨C.image f,card_image_le.trans hC,?_⟩
  rintro _ ⟨x,hx',rfl⟩
  obtain ⟨y,hy,he⟩ := hx x hx'
  refine ⟨f y,mem_image_of_mem _ hy,(hh x y).trans ?_⟩
  rw [s_add]
  exact mul_le_mul_of_nonneg_right he (s_nonneg _)

lemma Budget.scale {n m u : ℕ} (h : Budget n u K) (hle : m ≤ n) : Budget m u K := by
  obtain ⟨C,hC,hx⟩ := h
  refine ⟨C,hC,fun x hk => ?_⟩
  obtain ⟨y,hy,hd⟩ := hx x hk
  exact ⟨y,hy,hd.trans (s_anti hle)⟩

lemma base_cover (x : E) (h : ∀ y ∈ K, dist y x ≤ 1) : Budget 0 1 K :=
  ⟨{x},by simp,fun y hy => ⟨x,by simp,by rw [s_zero]; exact h y hy⟩⟩

lemma syst_cover {f : Letter → E → E} {m : ℕ} (hi : K ⊆ ⋃ i, f i '' K)
    (hc : ∀ i x y, dist (f i x) (f i y) ≤ dist x y * s m)
    (h0 : Budget 0 1 K) (k : ℕ) : Budget (m*k) (6^k) K := by
  induction k with
  | zero => simpa using h0
  | succ k ih =>
    have ht := Budget.sum univ (fun i => f i '' K) (fun _ => 6^k)
      (fun i _ => Budget.image (hc i) ih)
    simp only [sum_const,card_univ,card_letter,smul_eq_mul,mem_univ,Set.iUnion_true] at ht
    rw [Nat.mul_succ,pow_succ,mul_comm (6^k)]
    exact ht.restrict hi

lemma plane_unit {p : Plane} (h : p ∈ box) : dist p ((0,1) : Plane) ≤ 1 := by
  rcases h with ⟨⟨h1,h2⟩,⟨h3,h4⟩⟩
  rw [Prod.dist_eq,Real.dist_eq,Real.dist_eq,max_le_iff,abs_le,abs_le]
  simp only
  constructor <;> constructor <;> linarith

lemma plane_six {t : ℝ} {K : Set Plane} (hf : Fixed (F t) K) (hb : K ⊆ box) (n : ℕ) :
    Budget n (6^n) K := by
  have hh : ∀ i x y, dist (F t i x) (F t i y) ≤ dist x y * s 1 := by
    intro i x y; rw [s_one,← div_eq_mul_one_div]; exact F_contract t i x y
  simpa using syst_cover hf.inv.subset hh (base_cover (0,1) (fun _ h => plane_unit (hb h))) n

lemma Z_unit {x : ℝ} (h : x ∈ Set.Icc (0:ℝ) (1/2)) : dist x 0 ≤ 1 := by
  rw [Real.dist_eq,sub_zero,abs_of_nonneg h.1]
  linarith [h.2]

lemma space_six {t : ℝ} {L : Set Space} (hf : Fixed (G t) L) (hb : L ⊆ cube) (n : ℕ) :
    Budget n (6^n) L := by
  have hh : ∀ i x y, dist (G t i x) (G t i y) ≤ dist x y * s 1 := by
    intro i x y; rw [s_one,← div_eq_mul_one_div]; exact G_contract t i x y
  have h0 : Budget 0 1 L := base_cover ((0,1),0) (fun _ h =>
    max_le (plane_unit (hb h).1) (Z_unit (hb h).2))
  simpa using syst_cover hf.inv.subset hh h0 n

lemma lift_budget {t : ℝ} {L : Set Space} (hf : Fixed (G t) L) (hb : L ⊆ cube)
    {n u : ℕ} (h : Budget n u (Prod.fst '' L)) : Budget n (u * 6^(n/80+1)) L := by
  have hi : Prod.snd '' L ⊆ ⋃ i, Z i '' (Prod.snd '' L) := by
    rintro _ ⟨x,hx,rfl⟩
    obtain ⟨i,y,hy,rfl⟩ := hf.peel hx
    exact Set.mem_iUnion.mpr ⟨i,_,Set.mem_image_of_mem _ hy,rfl⟩
  have h0 : Budget 0 1 (Prod.snd '' L) := by
    refine base_cover 0 ?_
    rintro _ ⟨x,hx,rfl⟩
    exact Z_unit (hb hx).2
  have hz := (syst_cover hi (fun i x y => (Z_dist i x y).le) h0 (n/80+1)).scale
    (show n ≤ 80*(n/80+1) by omega)
  exact (h.prod hz).restrict (fun x hx => ⟨Set.mem_image_of_mem _ hx, Set.mem_image_of_mem _ hx⟩)

end OscillatingBox
