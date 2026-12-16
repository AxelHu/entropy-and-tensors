import TriangleClouds.Cubic

noncomputable section
namespace TriangleClouds
open Finset Metric Filter Topology
open scoped Classical NNReal ENNReal

def ibit (i : Bool) : ℤ := if i then 1 else 0

def value (p : ℝ) : List Bool → ℝ
  | [] => 0
  | i::u => p * value p u + ibit i

lemma value_append (p : ℝ) (u v : List Bool) :
    value p (u++v) = value p u + p^u.length * value p v := by
  induction u with
  | nil => simp [value]
  | cons i u ih =>
    rw [List.cons_append,value,ih,value,List.length_cons,pow_succ]
    ring

variable {p : ℝ} (hp : Root p)

def bound (p : ℝ) (n : ℕ) := cost p * (rad p^n-1)

include hp

lemma expand {u v : List Bool} {a b c : ℤ}
    (he : value p u - value p v = a + (b : ℝ)*p + c*p^2)
    (h : Q p a b c ≤ bound p u.length ^ 2) (i j : Bool) :
    let e := ibit i - ibit j
    value p (i::u) - value p (j::v) =
       ((2*c+e : ℤ) : ℝ) + ((a+2*c : ℤ):ℝ)*p + b*p^2 ∧
    Q p (2*c+e : ℤ) (a+2*c : ℤ) b ≤ bound p (i::u).length ^ 2 := by
  dsimp only
  constructor
  · rw [value,value]
    push_cast
    linear_combination p*he + (c:ℝ)*hp.cubic
  · have hn : 0 ≤ bound p u.length :=
      mul_nonneg hp.cost_pos.le (sub_nonneg.mpr (one_le_pow₀ hp.rad_gt.le))
    have hd : |((ibit i - ibit j : ℤ):ℝ)| ≤ 1 := by
      cases i <;> cases j <;> norm_num [ibit]
    have e : rad p * bound p u.length + 1 = bound p (i::u).length := by
      unfold bound
      rw [List.length_cons,pow_succ]
      linear_combination -hp.cost_rad
    have g := growth hp h hn hd
    rw [e] at g
    push_cast at g ⊢
    exact g

lemma representation {u v : List Bool} (h : u.length = v.length) :
    ∃ a b c : ℤ, value p u - value p v = a + (b:ℝ)*p + c*p^2 ∧
      Q p a b c ≤ bound p u.length ^ 2 := by
  induction u generalizing v with
  | nil =>
    have hv : v = [] := List.length_eq_zero_iff.mp h.symm
    exact ⟨0,0,0,by simp [value,hv],by simp [Q,bound]⟩
  | cons i u ih =>
    cases v with
    | nil => simp at h
    | cons j v =>
      obtain ⟨a,b,c,he,hg⟩ := ih (by simpa using h : u.length = v.length)
      exact ⟨2*c+(ibit i-ibit j),a+2*c,b,expand hp he hg i j⟩

end TriangleClouds
