import DiagonalDimension.Rates
import DiagonalDimension.Replica
import DiagonalDimension.Sibling

/-! Record letter multiplicities at each time instead of a list of all sampled words. -/
noncomputable section
namespace DiagonalDimension
open Finset
open scoped Classical
open PadicOverlap PadicOverlap.Law
open DiagonalOverlap

variable {A I : Type*} [Fintype A] {m n : ℕ}

lemma sum_counts {G : Type*} [AddCommMonoid G] (x : W A m) (f : A → G) :
    (∑ i, f (x i)) = ∑ a, (counts x a).val • f a := by
  rw [←sum_fiberwise univ x]
  refine sum_congr rfl fun a _ => ?_
  rw [count_card,←sum_const]
  exact sum_congr rfl fun i hi => congrArg f (mem_filter.mp hi).2

def countCode (x : W (W A n) m) (j : Fin n) := counts (fun i => x i j)

namespace DIFS
variable (D : DIFS A I)

def colors (x : W A n) := replica (Fin n) D.r x
def P (S : Finset I) (x : W A n) := D.X S x / D.L x

lemma L_colors {x y : W A n} (h : D.colors x = D.colors y) : D.L x = D.L y := by
  funext i
  rw [L_prod,L_prod]
  exact prod_congr rfl fun j _ => congrFun (congrFun h j) i

lemma B_cons (x : W A (n+1)) :
    D.B x = D.b (x 0) + D.r (x 0) * D.B (fun j : Fin n => x j.succ) := by
  simp only [B,List.ofFn_succ,trn]

theorem B_counts (x y : W (W A n) m) (u : Fin n → I → ℝ)
    (hx : ∀ i, D.colors (x i) = u) (hy : ∀ i, D.colors (y i) = u)
    (he : countCode x = countCode y) :
    ∑ i, D.B (x i) = ∑ i, D.B (y i) := by
  induction n with
  | zero => simp [B,trn]
  | succ n ih =>
    let xt (i : Fin m) (j : Fin n) := x i j.succ
    let yt (i : Fin m) (j : Fin n) := y i j.succ
    have hx' i : D.r (x i 0) = u 0 := congrFun (hx i) 0
    have hy' i : D.r (y i 0) = u 0 := congrFun (hy i) 0
    have ht := ih xt yt (fun j => u j.succ)
      (fun i => funext fun j => congrFun (hx i) j.succ)
      (fun i => funext fun j => congrFun (hy i) j.succ)
      (funext fun j => congrFun he j.succ)
    have hb : ∑ i, D.b (x i 0) = ∑ i, D.b (y i 0) := by
      rw [sum_counts (fun i => x i 0) D.b,sum_counts (fun i => y i 0) D.b,
        show counts (fun i => x i 0) = counts (fun i => y i 0) from congrFun he 0]
    simp only [D.B_cons,hx',hy',sum_add_distrib,←mul_sum,hb]
    exact congrArg (_ + u 0 * ·) ht

lemma P_counts (S : Finset I) (v : W A n)
    (x y : W (W A n) m) (hx : ∀ i, D.colors (x i) = D.colors v)
    (hy : ∀ i, D.colors (y i) = D.colors v) (he : countCode x = countCode y) :
    familySum (Fin m) (D.P S) x = familySum (Fin m) (D.P S) y := by
  have h := D.B_counts x y _ hx hy he
  simp only [familySum,P,X,fun i => D.L_colors (hx i),fun i => D.L_colors (hy i),
    div_eq_mul_inv,←sum_mul,←map_sum,h]

end DIFS

end DiagonalDimension
