import PricedCover.Character
import PricedCover.Endpoints

/-! A zero contraction in the tag slot is a union of standard boxes,
indexed by additive-demand covers. -/
namespace PricedCover
open Finset Function LocalDecoder
noncomputable section
variable {p m : ℕ} {I V : Type}

open scoped Classical
variable [NeZero p] {Q : ℕ}

lemma tested (t : ℕ) (ht : t ≤ m) (x : Cyc p m) (hp : p.Prime) :
    p^(m-t) • x = 0 ↔ dv p t (x.val:ℤ) := by
  have e : p^(m-t) • x = 0 ↔ dv p m ((p:ℤ)^(m-t) * (x.val:ℤ)) := by
    rw [←dv.cast,Int.cast_mul,dv.uncast,Int.cast_pow,Int.cast_natCast,←Nat.cast_pow,
      ←nsmul_eq_mul]
  rw [e]
  refine ⟨fun h => h.drop hp (Nat.sub_add_cancel ht).le,fun h => ?_⟩
  simpa only [Nat.sub_add_cancel ht] using h.scale (m-t)

lemma precision (hp : p.Prime) (x : Fin Q → Cyc p m) :
    ∃ n : Fin (m+1), (∀ j, p^(m-n.val) • x j = 0) ∧
      (n.val < m → ∃ j, ¬dv p (n.val + 1) ((x j).val:ℤ)) := by
  let P := fun t => ∀ j, dv p t ((x j).val:ℤ)
  let n := Nat.findGreatest P m
  have le : n ≤ m := Nat.findGreatest_le m
  have h : P n := Nat.findGreatest_spec (Nat.zero_le m) (fun j => dv.base p _ : P 0)
  refine ⟨⟨n,Nat.lt_succ_of_le le⟩, fun j => (tested n le _ hp).mpr (h j), ?_⟩
  intro lt
  by_contra! no
  exact Nat.findGreatest_is_greatest (P:=P) (show n < n+1 by omega) lt no

omit [NeZero p] in
lemma product_nondvd (hp : p.Prime) (a : I → ℕ) (x : I → ℤ)
    (s : Finset I) (h : ∀ i, ¬dv p (a i + 1) (x i)) :
    ¬dv p ((∑ i ∈ s, a i)+1) (∏ i ∈ s, x i) := by
  induction s using Finset.induction_on with
  | empty => simpa [dv] using (show ¬(p:ℤ) ∣ 1 from by exact_mod_cast hp.not_dvd_one)
  | @insert i s hi ih =>
    rw [sum_insert hi,prod_insert hi]
    exact nondvd_mul hp (h i) ih

variable [Fintype I] [DecidableEq I] [Fintype V] [DecidableEq V]

lemma edge_test (hp : p.Prime) (c : (I → V) → ℕ) (hc : ∀ d, c d ≤ m)
    (x : Data p m I V) (h : x ∈ silence p m c) (e : I → V) :
    dv p (c e) (∏ i, ((x i (e i)).val:ℤ)) := by
  let z : Tags p m I V := fun d => if d = e then 1 else 0
  have a := (mem_filter.mp h).2 z
  unfold tensor at a
  rw [sum_eq_single_of_mem e (mem_univ _) (by
    intro d _ ne; simp [edge,z,ne])] at a
  have b : p^(m-c e) • (∏ i, x i (e i)) = 0 := by
    simpa [edge,z,nsmul_eq_mul,mul_comm] using a
  have eq : ((∏ i, ((x i (e i)).val:ℤ) : ℤ) : Cyc p m) =
      ∏ i, x i (e i) := by rw [Int.cast_prod];simp
  rw [←eq,nsmul_eq_mul,Nat.cast_pow,←Int.cast_natCast,←Int.cast_pow,←Int.cast_mul,
    dv.cast] at b
  exact b.drop hp (Nat.sub_add_cancel (hc e)).le

def block (K : I → Obs p m V) :=
  (univ : Finset (Data p m I V)).filter fun x => ∀ i, x i ∈ K i

def tiles (p m Q : ℕ) [NeZero p] (a : I → V → ℕ) :=
  block fun i => coord p m (fun u : V × Fin Q => a i u.1)

theorem tile_cover (hp : p.Prime) (c : (I → V) → ℕ) (hc : ∀ d, c d ≤ m)
    (x : Data p m I (V × Fin Q)) (h : x ∈ silence p m (blow Q c)) :
    ∃ a : I → V → Fin (m+1), AddCover c (fun i v => (a i v).val) ∧
      x ∈ tiles p m Q (fun i v => (a i v).val) := by
  choose a hit miss using fun i v => precision hp (fun j => x i (v,j))
  refine ⟨a,?_,mem_filter.mpr ⟨mem_univ _,fun i =>
    (coord_iff _ _).mpr fun u => hit i u.1 u.2⟩⟩
  intro e
  by_contra! bad
  have lt (i) : (a i (e i)).val < m :=
    ((single_le_sum (f:=fun j => (a j (e j)).val)
      (fun _ _ => Nat.zero_le _) (mem_univ i)).trans_lt bad).trans_le (hc e)
  choose j hj using fun i => miss i (e i) (lt i)
  let d := fun i => (e i,j i)
  have t := edge_test hp (blow Q c) (fun u => hc (fun i => (u i).1)) x h d
  exact product_nondvd hp (fun i => (a i (e i)).val)
    (fun i => ((x i (d i)).val:ℤ)) univ hj (t.weaken bad)

end
end PricedCover
