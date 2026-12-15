import DiagonalDimension.WindowCost

/-! Choose unequal separated bands long enough to pay for the entire omitted history. -/
noncomputable section
namespace DiagonalDimension
open Finset
open scoped Classical
open PadicOverlap PadicOverlap.Law
open DiagonalOverlap

open Filter Topology

theorem arrange {P : ℕ → ℕ → ℕ → Prop} (hp : ∀ a, ∃ n m, P a n m) (k : ℕ) :
    ∀ᶠ t : ℕ in atTop, ∃ (a n m : Fin k → ℕ), ordered m n a ∧
      ∀ i, ends (a i) (m i) (n i) ≤ t ∧ P (a i) (n i) (m i) := by
  choose n m h using hp
  let b : ℕ → ℕ := Nat.rec 0 (fun _ a => ends a (m a) (n a))
  have step (i : ℕ) : b (i+1) = ends (b i) (m (b i)) (n (b i)) := rfl
  have mono : Monotone b := monotone_nat_of_le_succ fun i => by
    rw [step,ends]
    omega
  filter_upwards [eventually_ge_atTop (b k)] with t ht
  refine ⟨fun i => b i, fun i => n (b i), fun i => m (b i), ?_, fun i =>
    ⟨(mono (show i.val+1 ≤ k from i.isLt)).trans ht,h (b i)⟩⟩
  intro i j hij
  rcases lt_or_gt_of_ne hij with e|e
  · exact Or.inl (mono (show i.val+1 ≤ j.val from e))
  · exact Or.inr (mono (show j.val+1 ≤ i.val from e))

variable {A I : Type*} [Fintype A] {t m n a M : ℕ}

namespace DIFS
variable (D : DIFS A I)

variable [Fintype I] (S : Finset I) (ε : ℝ)

def ValidBand (c C : ℝ) (a n m : ℕ) : Prop :=
  0 < n ∧ ∀ (t : ℕ), ends a m n ≤ t → ∀ x : W A t,
    c*n/2 ≤ pathTotal (fun _ => D.μ) (slot clock a)
      (D.billAt S ε (m:=m) (n:=n) a) x ∧
    pathTotal (fun _ => D.μ) (slot clock a)
      (D.billAt S ε (m:=m) (n:=n) a) x ≤ C*n

theorem bands (hr : D.Regime M) (hs : 0 < D.surplus S) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ ε : ℝ, 0 < ε → ∀ a, ∃ n m,
      D.ValidBand S ε c C a n m := by
  let B := allowance A I * AffineOverlap.budget 0
  have hB : 0 ≤ B := mul_nonneg D.allowance_nn (AffineOverlap.budget_nn 0)
  obtain ⟨c,hc,h⟩ := D.stake_lower S M hs
  refine ⟨c,B+1,hc,by positivity,fun ε hε a => ?_⟩
  obtain ⟨n,⟨hn,hsmall⟩,hh⟩ := (((eventually_gt_atTop (0:ℕ)).and
    (small_fixed ((Fintype.card I:ℝ)*a) (by positivity : 0 < c/2))).and (h ε hε)).exists
  obtain ⟨m,hm⟩ := eventually_atTop.1 hh
  refine ⟨n,m,hn,fun t ht x => ?_⟩
  let p := D.path hr x
  have h1 := D.total_cost S ε hr x ht
  have h2 : D.stake S ε p n (a+n*m) ≤ B*n := D.stake_upper S p ε n (a+n*m)
  have h3 : D.stake S ε p n a ≤ (Fintype.card I:ℝ)*a := by
    apply le_trans (sum_le_sum (s:=range a) fun i _ => D.potential_le S ε (p.r i) n)
    simp [mul_comm]
  have h4 : 0 ≤ D.stake S ε p n a := sum_nonneg fun i _ => D.potential_nn S ε (p.r i) n
  have h5 := hm (a+n*m) (by have := Nat.mul_le_mul_right m hn;omega) p
  change _ + D.stake S ε p n a = D.stake S ε p n (a+n*m) at h1
  constructor <;> linarith only [h1,h2,h3,h4,h5,hsmall,Nat.cast_nonneg (α:=ℝ) n]

end DIFS

end DiagonalDimension
