import PlaneDiameter.Frame

/-! Dual certificates allow signed comparison charges. -/
noncomputable section
open Finset Set
namespace PlaneDiameter
set_option maxHeartbeats 1200000
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [Nontrivial E]
variable {ι κ : Type} [Fintype ι] [Fintype κ]

def field {G : Type*} [Dist G] (q : κ → ℝ) (y : κ → G) (x : G) :=
  ∑ j, q j * dist x (y j)

theorem dual {p : ι → ℝ} {q : κ → ℝ} (hp : Law p) (hq : ∑ j, q j = 1)
    (x : ι → E) (y : κ → E) :
    pair p (dm x) ≤ 2 * avg p (fun i => field q y (x i)) - pair q (dm y) := by
  let w : ι ⊕ κ → ℝ := Sum.elim p (fun j => -q j)
  have hw : ∑ i, w i = 0 := by simp [w,Fintype.sum_sum_type,hp.sum,hq]
  have h := SteinerMatching.negative_type w (Sum.elim x y) hw
  have comm : (∑ j, ∑ i, q j*p i*dist (y j) (x i)) =
      ∑ i, ∑ j, p i*q j*dist (x i) (y j) := by
    rw [sum_comm]
    exact sum_congr rfl (fun i _ => sum_congr rfl
      (fun j _ => by rw [mul_comm (q j),dist_comm]))
  simp only [Fintype.sum_sum_type, w, Sum.elim_inl, Sum.elim_inr, neg_mul, mul_neg,
    sum_add_distrib, sum_neg_distrib] at h
  rw [comm] at h
  have hev : avg p (fun i => field q y (x i)) = ∑ i, ∑ j, p i*q j*dist (x i) (y j) := by
    simp only [avg,field,mul_sum,← mul_assoc]
  rw [hev]
  simp only [pair,dm]
  linarith

theorem limit_by_prices {q : κ → ℝ} (hq : ∑ j, q j = 1) (y : κ → E)
    {U : Set E} {M : ℝ}
    (h : ∀ z ∈ U, 2 * field q y z - pair q (dm y) ≤ M) : Limit U M := by
  intro ι _ p hp x hx
  refine (dual hp hq x y).trans ?_
  have h' := hp.mean_bound (f:=fun i => 2*field q y (x i) - pair q (dm y))
    (fun i => h _ (hx i))
  have id : avg p (fun i => 2 * field q y (x i) - pair q (dm y)) =
      2 * avg p (fun i => field q y (x i)) - pair q (dm y) := by
    unfold avg
    simp only [mul_sub,sum_sub_distrib]
    rw [← sum_mul,hp.sum,one_mul, mul_sum]
    congr 1
    exact sum_congr rfl (fun _ _ => by ring)
  exact id ▸ h'
