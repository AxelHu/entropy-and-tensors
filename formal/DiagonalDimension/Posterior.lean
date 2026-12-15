import DiagonalDimension.Mass

/-! Disintegration on finite partitions. Conditional laws on null cells are never used. -/
noncomputable section
namespace DiagonalDimension
open Finset
open scoped Classical
open PadicOverlap PadicOverlap.Law
open DiagonalOverlap

variable {Ω Γ K X Y Z : Type*} [Fintype Ω] [Fintype Γ]

variable (μ : Law Ω) (k : Ω → K)

def post (x : Ω) : Law Ω :=
  if h : 0 < μ.mass (cell k x) then
    { p := fun y => if k y = k x then μ.p y / μ.mass (cell k x) else 0
      nn := by
        intro y
        split
        · exact div_nonneg (μ.nn y) h.le
        · exact le_rfl
      total := by
        rw [←sum_filter]
        simpa only [mass,cell,div_eq_mul_inv, ←sum_mul] using div_self h.ne' }
  else μ

lemma post_eq {x y : Ω} (he : k y = k x) : post μ k y = post μ k x := by
  simp only [post,cell_eq he,he]

lemma post_p {x : Ω} (hx : 0 < μ.p x) (y : Ω) :
    (post μ k x).p y = if k y = k x then μ.p y / μ.mass (cell k x) else 0 := by
  rw [post,dif_pos (hx.trans_le (μ.self_le k x))]

lemma post_pos {x y : Ω} (hx : 0 < μ.p x) :
    0 < (post μ k x).p y ↔ 0 < μ.p y ∧ k y = k x := by
  rw [post_p μ k hx]
  split
  next he =>
    rw [and_iff_left he]
    exact div_pos_iff_of_pos_right (hx.trans_le (μ.self_le k x))
  next he => simp [he]

lemma post_symm (x y : Ω) :
    μ.p x * (post μ k x).p y = μ.p y * (post μ k y).p x := by
  rcases (μ.nn x).eq_or_lt with ex | hx <;> rcases (μ.nn y).eq_or_lt with ey | hy
  · simp [←ex,←ey]
  · simp [post_p μ k hy,←ex]
  · simp [post_p μ k hx,←ey]
  · rw [post_p μ k hx,post_p μ k hy]
    by_cases he : k y = k x
    · rw [if_pos he,if_pos he.symm, cell_eq he,←mul_div_assoc,←mul_div_assoc,mul_comm]
    · rw [if_neg he,if_neg (Ne.symm he),mul_zero,mul_zero]

lemma disintegrate (F : Ω → ℝ) :
    mean μ (fun x => mean (post μ k x) F) = mean μ F := by
  simp only [mean,mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun y _ => ?_
  simp only [←mul_assoc,←sum_mul]
  have h : (∑ x, μ.p x * (post μ k x).p y) = μ.p y := by
    simp_rw [fun x => post_symm μ k x y]
    rw [←mul_sum,total,mul_one]
  rw [h]

lemma disintegrate_on (F : Ω → Ω → ℝ) (hf : ∀ x y, k x = k y → F x y = F y y) :
    mean μ (fun x => mean (post μ k x) (F x)) = mean μ (fun y => F y y) := by
  rw [←disintegrate μ k (fun y => F y y)]
  refine mean_eq μ fun x hx => mean_eq _ fun y hy => ?_
  exact hf x y ((post_pos μ k hx).mp hy).2.symm

lemma post_prob (f : Ω → X) {x : Ω} (hx : 0 < μ.p x) :
    prob (post μ k x) f (f x) =
      prob μ (finer k f) (finer k f x) / prob μ k (k x) := by
  rw [prob_cell,prob_cell,prob_cell,mass]
  simp_rw [post_p μ k hx]
  rw [←sum_filter]
  have hs : (cell f x).filter (fun y => k y = k x) = cell (finer k f) x := by
    ext
    simp [finer,and_comm]
  rw [hs]
  simp only [mass, div_eq_mul_inv, ←sum_mul]

def CE (f : Ω → X) := μ.H (finer k f) - μ.H k

theorem CE_eq (f : Ω → X) :
    CE μ k f = mean μ (fun x => (post μ k x).H f) := by
  simp_rw [H_mean]
  rw [disintegrate_on μ k (fun x y => -Real.log (prob (post μ k x) f (f y)))
    (fun x y he => by simp only [post_eq μ k he]),CE,H_mean,H_mean,←mean_sub]
  refine mean_eq _ fun x hx => ?_
  rw [post_prob μ k f hx,Real.log_div (prob_pos μ _ hx).ne' (prob_pos μ k hx).ne']
  ring

theorem CE_nn (f : Ω → X) : 0 ≤ CE μ k f := by
  rw [CE_eq]
  exact mean_nn μ fun _ => H_ge _ _

end DiagonalDimension
