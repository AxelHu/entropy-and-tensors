import OscillatingBox.System

/-! Both Euclidean and maximum-metric estimates, and a disjoint enclosure for the lift. -/
noncomputable section
namespace OscillatingBox
open Finset Metric Filter Topology
open scoped Classical NNReal ENNReal

def sq (x y : Plane) : ℝ := (x.1-y.1)^2 + (x.2-y.2)^2

lemma sq_bounds (x y : Plane) : dist x y ^ 2 ≤ sq x y ∧ sq x y ≤ 2 * dist x y ^ 2 := by
  rw [Prod.dist_eq,Real.dist_eq,Real.dist_eq]
  unfold sq
  rcases le_total |x.1-y.1| |x.2-y.2| with h|h
  · have hd := pow_le_pow_left₀ (abs_nonneg _) h 2
    rw [sq_abs,sq_abs] at hd
    rw [max_eq_right h,sq_abs]
    constructor <;> nlinarith
  · have hd := pow_le_pow_left₀ (abs_nonneg _) h 2
    rw [sq_abs,sq_abs] at hd
    rw [max_eq_left h,sq_abs]
    constructor <;> nlinarith

lemma sqF (t : ℝ) (d : Letter) (x y : Plane) :
    sq (F t d x) (F t d y) ≤ sq x y / 2 := by
  have h := pow_le_pow_left₀ dist_nonneg (F_contract t d x y) 2
  linarith [(sq_bounds (F t d x) (F t d y)).2,(sq_bounds x y).1]

def cubeSq (x y : Space) : ℝ := sq x.1 y.1 + (x.2-y.2)^2

lemma sqG (t : ℝ) (d : Letter) (x y : Space) :
    cubeSq (G t d x) (G t d y) ≤ cubeSq x y / 2 := by
  have h : dist (Z d x.2) (Z d y.2) ≤ dist x.2 y.2 / 2 := by
    rw [Z_dist,div_eq_mul_one_div]
    exact mul_le_mul_of_nonneg_left ((s_anti (show 1 ≤ 80 by decide)).trans_eq s_one) dist_nonneg
  have ht := pow_le_pow_left₀ dist_nonneg h 2
  rw [Real.dist_eq,sq_abs,Real.dist_eq,div_pow,sq_abs] at ht
  simp only [cubeSq,G]
  nlinarith [sqF t d x.1 y.1]

lemma bit_bounds (u : Bool) : 0 ≤ bit u ∧ bit u ≤ 1 := by
  cases u <;> norm_num [bit]

lemma F_maps {t : ℝ} (ht : 0 ≤ t ∧ t ≤ 1) (d : Letter) {x : Plane} (hx : x ∈ box) :
    F t d x ∈ box := by
  rcases hx with ⟨⟨h1,h2⟩,⟨h3,h4⟩⟩
  rcases d with ⟨i,j⟩|u
  · have hi := bit_bounds i
    have hj := bit_bounds j
    norm_num [box,F]
    have hm := mul_nonneg ht.1 hj.1
    have hn := mul_le_one₀ ht.2 hj.1 hj.2
    grind
  · have hu := bit_bounds u
    norm_num [box,F,s]
    grind

lemma Z_maps (d : Letter) {z : ℝ} (hz : z ∈ Set.Icc (0:ℝ) (1/2)) :
    Z d z ∈ Set.Icc (0:ℝ) (1/2) := by
  have h : (tag d : ℝ) ≤ 5 := by exact_mod_cast tag_le d
  rcases hz with ⟨hz,hz'⟩
  refine ⟨mul_nonneg (by positivity) (s_nonneg _),?_⟩
  unfold Z
  have ht : s 80 ≤ 1/16 := (s_anti (show 4 ≤ 80 by decide)).trans (by norm_num [s])
  nlinarith [s_pos 80]

lemma G_maps {t : ℝ} (ht : 0 ≤ t ∧ t ≤ 1) (d : Letter) {x : Space} (hx : x ∈ cube) :
    G t d x ∈ cube :=
  ⟨F_maps ht d hx.1,Z_maps d hx.2⟩

lemma tag_unique {i j : Letter} {x y : ℝ}
    (hx : x ∈ Set.Icc (0:ℝ) (1/2)) (hy : y ∈ Set.Icc (0:ℝ) (1/2))
    (he : Z i x = Z j y) : i = j := by
  have h := mul_right_cancel₀ (s_pos _).ne' he
  apply tag_inj
  rcases lt_trichotomy (tag i) (tag j) with h'|h'|h'
  · have : (tag i:ℝ) + 1 ≤ (tag j:ℝ) := by exact_mod_cast Nat.succ_le_of_lt h'
    linarith [hx.2,hy.1]
  · exact h'
  · have : (tag j:ℝ) + 1 ≤ (tag i:ℝ) := by exact_mod_cast Nat.succ_le_of_lt h'
    linarith [hy.2,hx.1]

lemma disjoint_G {t : ℝ} {K : Set Space} (hK : K ⊆ cube) :
    Pairwise fun i j => Disjoint (G t i '' K) (G t j '' K) := by
  intro i j hij
  refine Set.disjoint_left.mpr ?_
  rintro _ ⟨x,hx,rfl⟩ ⟨y,hy,he⟩
  exact hij (tag_unique (hK hx).2 (hK hy).2 (congrArg Prod.snd he.symm))

end OscillatingBox
