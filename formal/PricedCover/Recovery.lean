import PricedCover.Gauge

/-! Inside a valuation type and a nonzero fibre, retain at most
one ring element per base vertex. This fixes every active coordinate
up to the higher precision specified by its cap. -/
namespace PricedCover
open Finset Function LocalDecoder
noncomputable section
variable {p m : ℕ} {I V : Type}

open scoped Classical
variable [Fintype I] [DecidableEq I] [Fintype V] [NeZero p]
  {Q : ℕ} {x y z : Point p m Q I V} {c : (I → V) → ℕ} {a : I → V → ℕ}
  {u : Positions Q I V}

def marks (u : Positions Q I V) (y : Point p m Q I V) := fun i v => y i (v,u i v)

lemma active_pivot (hp : p.Prime) (hc : ∀ e, c e ≤ m)
    (px : Attains x a u) (hy : Gauge a y)
    (he : tensor (blow Q c) x = tensor (blow Q c) y)
    (e : I → V) (i : I) (lt : a i (e i) < leftOver c a i e) :
    ¬dv p ((∑ j ∈ univ.erase i, a j (e j)) + 1)
      (monomial y e (fun j => u j (e j)) (univ.erase i)) := by
  let t := fun j => u j (e j)
  have q : ∑ j, a j (e j) < c e := by
    rw [←sum_erase_add _ _ (mem_univ i)]
    unfold leftOver at lt;omega
  have h₀ (j : I) : a j (e j) < m :=
    ((single_le_sum (f:=fun r => a r (e r)) (fun _ _ => Nat.zero_le _) (mem_univ j)).trans_lt q).trans_le
      (hc e)
  have mx : ¬dv p ((∑ j, a j (e j)) + 1) (monomial x e t univ) :=
    product_nondvd hp (fun j => a j (e j)) (fun j => ((x j (e j,t j)).val:ℤ)) univ
      (fun j => px j (e j) (h₀ j))
  intro bad
  have my : dv p ((∑ j, a j (e j))+1) (monomial y e t univ) := by
    rw [←sum_erase_add _ _ (mem_univ i),add_right_comm]
    unfold monomial
    rw [←prod_erase_mul _ _ (mem_univ i)]
    exact bad.mul ((hy i (e i)).1 _)
  apply mx
  simpa only [sub_add_cancel] using ((tensor_equal hp hc he e t).weaken q).add my

omit [Fintype V] [NeZero p] in
lemma mono_difference (same : marks u y = marks u z) (e : I → V) (i : I) (j : Fin Q) :
    let t := fun r => u r (e r)
    monomial y e (update t i j) univ - monomial z e (update t i j) univ =
      monomial y e t (univ.erase i) *
        (((y i (e i,j)).val:ℤ) - ((z i (e i,j)).val:ℤ)) := by
  intro t
  have key (b : Point p m Q I V) : monomial b e (update t i j) univ =
      monomial b e t (univ.erase i) * ((b i (e i,j)).val:ℤ) := by
    unfold monomial
    rw [←prod_erase_mul _ _ (mem_univ i),update_self]
    congr 1
    exact prod_congr rfl fun k hk => by rw [update_of_ne (mem_erase.mp hk).1]
  have agree : monomial y e t (univ.erase i) = monomial z e t (univ.erase i) := by
    apply prod_congr rfl
    intro r _
    have e₀ : y r (e r,t r) = z r (e r,t r) := congrFun (congrFun same r) (e r)
    rw [e₀]
  rw [key,key,agree,mul_sub]

lemma recover_one (hp : p.Prime) (hc : ∀ e, c e ≤ m)
    (px : Attains x a u) (hy : Gauge a y) (hz : Gauge a z)
    (e₁ : tensor (blow Q c) x = tensor (blow Q c) y)
    (e₂ : tensor (blow Q c) y = tensor (blow Q c) z)
    (same : marks u y = marks u z) (i : I) (e : I → V) (j : Fin Q) :
    dv p (leftOver c a i e) (((y i (e i,j)).val:ℤ) - ((z i (e i,j)).val:ℤ)) := by
  by_cases l : a i (e i) < leftOver c a i e
  · have b := active_pivot hp hc px hy e₁ e i l
    have d := tensor_equal hp hc e₂ e (update (fun r => u r (e r)) i j)
    rw [mono_difference same e i j] at d
    by_contra no
    have w := nondvd_mul hp b (b:=leftOver c a i e - 1)
      (by rwa [Nat.sub_add_cancel (by omega : 1 ≤ leftOver c a i e)])
    exact w (d.weaken (by unfold leftOver at *;omega))
  exact (((hy i (e i)).1 j).sub ((hz i (e i)).1 j)).weaken (le_of_not_gt l)

lemma recover [DecidableEq V] (hp : p.Prime) (hc : ∀ e, c e ≤ m)
    (ha : ∀ i v, a i v ≤ m) (px : Attains x a u) (hy : Gauge a y) (hz : Gauge a z)
    (e₁ : tensor (blow Q c) x = tensor (blow Q c) y)
    (e₂ : tensor (blow Q c) y = tensor (blow Q c) z)
    (same : marks u y = marks u z) :
    y-z ∈ tiles p m Q (cap c a) := by
  apply mem_filter.mpr
  refine ⟨mem_univ _,fun i => (coord_iff _ _).mpr ?_⟩
  rintro ⟨v,j⟩
  let val := ((y i (v,j)).val:ℤ) - ((z i (v,j)).val:ℤ)
  have hit : dv p (cap c a i v) val := by
    suffices l : ∀ n, n ≤ cap c a i v → dv p n val from l _ le_rfl
    intro n hn
    rcases le_max_iff.mp hn with h|h
    · exact (((hy i v).1 j).sub ((hz i v).1 j)).weaken h
    by_cases q : n = 0
    · rw [q];exact dv.base _ _
    obtain ⟨e,he,hu⟩ := (Finset.le_sup_iff (Nat.pos_of_ne_zero q)).mp h
    have ev := (mem_filter.mp he).2
    subst v
    exact (recover_one hp hc px hy hz e₁ e₂ same i e j).weaken hu
  have tt := hit.scale (m-cap c a i v)
  rw [Nat.sub_add_cancel (cap_bounds c a hc ha i v),←dv.cast,Int.cast_mul,
    Int.cast_pow,Int.cast_natCast,←Nat.cast_pow,←nsmul_eq_mul] at tt
  simpa only [val,Int.cast_sub,dv.uncast,Pi.sub_apply] using tt

end
end PricedCover
