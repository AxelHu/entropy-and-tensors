import OscillatingBox.Power

/-! The six planar letters and the separated lift. -/
noncomputable section
namespace OscillatingBox
open Finset Metric Filter Topology
open scoped Classical NNReal ENNReal

abbrev Plane := ℝ × ℝ
abbrev Space := Plane × ℝ
abbrev Letter := (Bool × Bool) ⊕ Bool

def bit (i : Bool) : ℝ := i.toNat

def tag : Letter → ℕ
  | .inl (i,j) => 2*i.toNat + j.toNat
  | .inr u => 4 + u.toNat

lemma tag_le (i : Letter) : tag i ≤ 5 := by
  rcases i with ⟨_|_,_|_⟩|(_|_) <;> decide

lemma tag_inj : Function.Injective tag := by
  intro i j h
  rcases i with ⟨_|_,_|_⟩|(_|_) <;> rcases j with ⟨_|_,_|_⟩|(_|_) <;>
    first | rfl | contradiction

lemma card_letter : Fintype.card Letter = 6 := by
  simp [Letter,Fintype.card_prod]

def F (t : ℝ) : Letter → Plane → Plane
  | .inl (i,j), (x,y) => (x/4, (y+bit i + t*bit j)/2)
  | .inr u, (x,y) => ((x+bit u)/2, (x+bit u)/2 + s 24 * (y-x))

def Z (d : Letter) (z : ℝ) := (z + tag d) * s 80
def G (t : ℝ) (d : Letter) (x : Space) := (F t d x.1, Z d x.2)

def box : Set Plane := Set.Icc 0 1 ×ˢ Set.Icc 0 2
def cube : Set Space := box ×ˢ Set.Icc 0 (1/2)

lemma F_bij (t : ℝ) (i : Letter) : Function.Bijective (F t i) := by
  rcases i with ⟨i,j⟩|u
  · constructor
    · rintro ⟨x,y⟩ ⟨x',y'⟩ h
      simp [F] at h
      ext <;> simp only <;> linarith
    · rintro ⟨x,y⟩
      exact ⟨(4*x,2*y-bit i-t*bit j),by ext <;> simp [F]; ring⟩
  · constructor
    · rintro ⟨x,y⟩ ⟨x',y'⟩ h
      norm_num [F,s] at h
      ext <;> simp only <;> linarith
    · rintro ⟨x,y⟩
      exact ⟨(2*x-bit u,(2*x-bit u)+(y-x)*2^24),by ext <;> norm_num [F,s]; ring⟩

lemma G_bij (t : ℝ) (i : Letter) : Function.Bijective (G t i) := by
  constructor
  · rintro ⟨x,z⟩ ⟨y,w⟩ h
    simp [G,Z] at h
    refine Prod.ext ((F_bij t i).1 h.1) ?_
    exact h.2.resolve_right (s_pos _).ne'
  · rintro ⟨x,z⟩
    obtain ⟨y,hy⟩ := (F_bij t i).2 x
    exact ⟨(y,z/s 80-tag i),by simp [G,Z,hy,(s_pos _).ne']⟩

lemma F_contract (t : ℝ) (d : Letter) (x y : Plane) :
    dist (F t d x) (F t d y) ≤ dist x y / 2 := by
  have hx : |x.1 - y.1| ≤ dist x y := by rw [Prod.dist_eq,Real.dist_eq]; exact le_max_left _ _
  have hy : |x.2 - y.2| ≤ dist x y := by
    rw [Prod.dist_eq,Real.dist_eq,Real.dist_eq]; exact le_max_right _ _
  rw [abs_le] at hx hy
  rcases d with ⟨i,j⟩|u <;>
    rw [Prod.dist_eq,Real.dist_eq,Real.dist_eq,max_le_iff,abs_le,abs_le] <;>
    norm_num [F,s] <;> constructor <;> constructor <;> linarith

lemma Z_dist (d : Letter) (x y : ℝ) : dist (Z d x) (Z d y) = dist x y * s 80 := by
  simp only [Real.dist_eq,Z,← sub_mul,add_sub_add_right_eq_sub,abs_mul,
    abs_of_pos (s_pos 80)]

lemma G_contract (t : ℝ) (d : Letter) (x y : Space) :
    dist (G t d x) (G t d y) ≤ dist x y / 2 := by
  rw [Prod.dist_eq, Prod.dist_eq (x:=x),max_le_iff]
  refine ⟨(F_contract t d _ _).trans (by gcongr; exact le_max_left _ _), ?_⟩
  change dist (Z d x.2) (Z d y.2) ≤ _
  rw [Z_dist, div_eq_mul_one_div]
  exact mul_le_mul (le_max_right _ _) ((s_anti (show 1 ≤ 80 by decide)).trans_eq s_one)
    (s_nonneg _) (le_trans dist_nonneg (le_max_left _ _))

end OscillatingBox
