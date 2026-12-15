import PlanarStar.Polynomial
import Mathlib.Data.Real.Basic
import Mathlib.Algebra.Order.Monoid.Prod
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! A common signed monomial expansion over the reals and integers.
Only its cardinality and the three component degrees have to be tracked;
no enumeration of this expansion is part of the computation. -/
open Finset
namespace PlanarStar
noncomputable section
set_option maxHeartbeats 900000

abbrev Cap := ℤ × ℤ × ℤ

structure Mon where
  s : ℤ
  x : ℕ
  y : ℕ
  z : ℕ

structure Site where
  u : ℝ
  v : ℝ
  t : ℝ
  b : ℤ

namespace Mon

def deg (a : Mon) : Cap := (a.x,a.y,a.z)
def pack (a : Mon) : ℕ := a.x + 47*a.y + 1645*a.z
def num (a : Mon) (p : Site) : ℤ := a.s * p.b ^ a.pack
def atR (a : Mon) (p : Site) : ℝ := a.s * p.u^a.x * p.v^a.y * p.t^a.z
def times (a b : Mon) : Mon := ⟨a.s*b.s,a.x+b.x,a.y+b.y,a.z+b.z⟩
def flip (a : Mon) : Mon := { a with s := -a.s }

lemma times_deg (a b : Mon) : (a.times b).deg = a.deg+b.deg := by
  simp [deg, times, Prod.mk_add_mk]
lemma times_num (a b : Mon) (p : Site) : (a.times b).num p = a.num p * b.num p := by
  have h : (a.times b).pack = a.pack + b.pack := by simp [times,pack]; omega
  rw [num, h, pow_add]
  unfold num times
  ring
lemma times_real (a b : Mon) (p : Site) : (a.times b).atR p = a.atR p * b.atR p := by
  simp only [atR, times, Int.cast_mul, pow_add]
  ring
end Mon

def Expand (p : Site) (n : ℕ) (d : Cap) (a : ℤ) (x : ℝ) : Prop :=
  ∃ (ι : Type) (_ : Fintype ι) (v : ι → Mon), Fintype.card ι ≤ n ∧
    (∀ i, (v i).s.natAbs = 1) ∧ (∀ i, (v i).deg ≤ d) ∧
    a = ∑ i, (v i).num p ∧ x = ∑ i, (v i).atR p

namespace Expand

variable {p : Site} {n m : ℕ} {d e : Cap} {a b : ℤ} {x y : ℝ}

lemma mono (h : Expand p n d a x) (hn : n ≤ m) (hd : d ≤ e) :
    Expand p m e a x := by
  obtain ⟨ι,_,v,hi,hv,hc,h1,h2⟩ := h
  exact ⟨ι,‹Fintype ι›,v,hi.trans hn,hv,fun i => (hc i).trans hd,h1,h2⟩

lemma of_zero_size (h : Expand p 0 d a x) : Expand p m e a x := by
  obtain ⟨ι,_,v,hi,hv,_,h1,h2⟩ := h
  haveI : IsEmpty ι := Fintype.card_eq_zero_iff.mp (by omega)
  exact ⟨ι,‹Fintype ι›,v,by omega,hv,fun i => isEmptyElim i,h1,h2⟩

lemma const (p : Site) (n : ℕ) : Expand p n 0 n n := by
  refine ⟨Fin n,inferInstance,fun _ => ⟨1,0,0,0⟩,by simp,fun _ => rfl,fun _ => le_rfl,?_,?_⟩
  · simp [Mon.num,Mon.pack]
  · simp [Mon.atR]

lemma atom (p : Site) (z : Mon) (hz : z.s.natAbs=1) :
    Expand p 1 z.deg (z.num p) (z.atR p) :=
  ⟨Unit,inferInstance,fun _ => z,by simp,fun _ => hz,fun _ => le_rfl,by simp,by simp⟩

lemma neg (h : Expand p n d a x) : Expand p n d (-a) (-x) := by
  obtain ⟨ι,_,v,hi,hv,hc,rfl,rfl⟩ := h
  refine ⟨ι,‹Fintype ι›,fun i => (v i).flip,hi,?_,hc,?_,?_⟩
  · simpa only [Mon.flip, Int.natAbs_neg] using hv
  · simp [Mon.flip,Mon.num,Mon.pack]
  · simp [Mon.flip,Mon.atR]

lemma add (h : Expand p n d a x) (k : Expand p m e b y) :
    Expand p (n+m) (d⊔e) (a+b) (x+y) := by
  obtain ⟨ι,_,v,hi,hv,hc,rfl,rfl⟩ := h
  obtain ⟨κ,_,w,hj,hw,he,rfl,rfl⟩ := k
  refine ⟨ι ⊕ κ,inferInstance,Sum.elim v w,?_,?_,?_,?_,?_⟩
  · rw [Fintype.card_sum]; exact Nat.add_le_add hi hj
  · exact fun i => Sum.rec hv hw i
  · rintro (i|i)
    · exact (hc i).trans le_sup_left
    · exact (he i).trans le_sup_right
  · rw [Fintype.sum_sum_type]; rfl
  · rw [Fintype.sum_sum_type]; rfl

lemma mul (h : Expand p n d a x) (k : Expand p m e b y) :
    Expand p (n*m) (d+e) (a*b) (x*y) := by
  obtain ⟨ι,_,v,hi,hv,hc,rfl,rfl⟩ := h
  obtain ⟨κ,_,w,hj,hw,he,rfl,rfl⟩ := k
  refine ⟨ι × κ,inferInstance,fun i => (v i.1).times (w i.2),?_,?_,?_,?_,?_⟩
  · rw [Fintype.card_prod]; exact Nat.mul_le_mul hi hj
  · intro i; simp [Mon.times,Int.natAbs_mul,hv,hw]
  · intro i; rw [Mon.times_deg]; exact add_le_add (hc _) (he _)
  · simp only [Fintype.sum_prod_type, Mon.times_num, Finset.sum_mul, Finset.mul_sum]
    exact Finset.sum_comm
  · simp only [Fintype.sum_prod_type, Mon.times_real, Finset.sum_mul, Finset.mul_sum]
    exact Finset.sum_comm

lemma sum {ι : Type*} (s : Finset ι) {q : ι → ℤ} {r : ι → ℝ}
    (h : ∀ i, Expand p n d (q i) (r i)) :
    Expand p (s.card*n) d (∑ i ∈ s, q i) (∑ i ∈ s, r i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simpa using (of_zero_size (m:=0) (e:=d) (const p 0))
  | @insert i s his ih =>
    rw [card_insert_of_notMem his, sum_insert his, sum_insert his, add_mul, one_mul, add_comm]
    simpa only [sup_idem] using (h i).add ih

lemma prod {ι : Type*} (s : Finset ι) {q : ι → ℤ} {r : ι → ℝ} {b : ι → ℕ} {k : ι → Cap}
    (h : ∀ i, Expand p (b i) (k i) (q i) (r i)) :
    Expand p (∏ i ∈ s, b i) (∑ i ∈ s, k i) (∏ i ∈ s, q i) (∏ i ∈ s, r i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using const p 1
  | @insert i s his ih =>
    rw [prod_insert his, sum_insert his, prod_insert his, prod_insert his]
    exact (h i).mul ih
end Expand
end
end PlanarStar
