import PricedCover.Margin

/-! A valuation type and pivots that work simultaneously at every edge. -/
namespace PricedCover
open Finset Function LocalDecoder
noncomputable section
variable {p m : ℕ} {I V : Type}

open scoped Classical
variable [NeZero p] {Q : ℕ}

abbrev Point (p m Q : ℕ) (I V : Type) := Data p m I (V × Fin Q)
abbrev Positions (Q : ℕ) (I V : Type) := I → V → Fin Q

def Gauge (a : I → V → ℕ) (x : Point p m Q I V) :=
  ∀ i v, (∀ j, dv p (a i v) ((x i (v,j)).val:ℤ)) ∧
    (a i v < m → ∃ j, ¬dv p (a i v + 1) ((x i (v,j)).val:ℤ))

lemma gauge_exists (hp : p.Prime) (x : Point p m Q I V) :
    ∃ a : Labels m I V, Gauge (numbers a) x := by
  choose a h l using fun i v => precision hp (fun j => x i (v,j))
  exact ⟨a,fun i v => ⟨fun j =>
    (tested _ (Nat.le_of_lt_succ (a i v).isLt) _ hp).mp (h i v j),l i v⟩⟩

def Attains (x : Point p m Q I V) (a : I → V → ℕ) (u : Positions Q I V) :=
  ∀ i v, a i v < m → ¬dv p (a i v + 1) ((x i (v,u i v)).val:ℤ)

omit [NeZero p] in
lemma Gauge.pivots {x : Point p m Q I V} {a : I → V → ℕ} (h : Gauge a x)
    [NeZero Q] : ∃ u, Attains x a u := by
  have t (i) (v) : ∃ j, a i v < m → ¬dv p (a i v + 1) ((x i (v,j)).val:ℤ) := by
    by_cases q : a i v < m
    · obtain ⟨j,hj⟩ := (h i v).2 q;exact ⟨j,fun _ => hj⟩
    exact ⟨0,fun hh => False.elim (q hh)⟩
  choose u hit using t
  exact ⟨u,hit⟩

variable [Fintype I] [DecidableEq I] [Fintype V] [DecidableEq V]

lemma Gauge.tile (hp : p.Prime) {x : Point p m Q I V} {a : I → V → ℕ} (h : Gauge a x)
    (ha : ∀ i v, a i v ≤ m) : x ∈ tiles p m Q a :=
  mem_filter.mpr ⟨mem_univ _,fun i => (coord_iff _ _).mpr fun u =>
    (tested _ (ha i u.1) _ hp).mpr ((h i u.1).1 u.2)⟩

lemma tile_silent (hp : p.Prime) (c : (I → V) → ℕ)
    {x : Point p m Q I V} {a : I → V → ℕ} (h : x ∈ tiles p m Q a)
    (ok : AddCover c a) : tensor (blow Q c) x = 0 := by
  ext z
  have cv : AddCover (blow Q c) (fun i u => a i u.1) := fun e => ok (fun i => (e i).1)
  exact from_add hp cv x (mem_filter.mp h).2 z Submodule.mem_top

def monomial (x : Point p m Q I V) (e : I → V) (t : I → Fin Q) (s : Finset I) : ℤ :=
  ∏ i ∈ s, ((x i (e i,t i)).val:ℤ)

omit [DecidableEq V] in
lemma tensor_equal (hp : p.Prime) {c : (I → V) → ℕ} (hc : ∀ e, c e ≤ m)
    {x y : Point p m Q I V} (he : tensor (blow Q c) x = tensor (blow Q c) y)
    (e : I → V) (t : I → Fin Q) : dv p (c e) (monomial x e t univ - monomial y e t univ) := by
  let d := fun i => (e i,t i)
  let z : Tags p m I (V × Fin Q) := fun u => if u = d then 1 else 0
  have readout (u : Point p m Q I V) : tensor (blow Q c) u z =
      p^(m-c e) • (monomial u e t univ : Cyc p m) := by
    unfold tensor
    rw [sum_eq_single_of_mem d (mem_univ _) (by intro a _ ne; simp [edge,z,ne])]
    simp [edge,z,monomial,Int.cast_prod,nsmul_eq_mul,d,mul_comm,blow]
  have h := sub_eq_zero.mpr ((readout x).symm.trans ((congrFun he z).trans (readout y)))
  rw [←smul_sub,←Int.cast_sub,nsmul_eq_mul,Nat.cast_pow,←Int.cast_natCast,
    ←Int.cast_pow,←Int.cast_mul,dv.cast] at h
  exact h.drop hp (Nat.sub_add_cancel (hc e)).le

end
end PricedCover
