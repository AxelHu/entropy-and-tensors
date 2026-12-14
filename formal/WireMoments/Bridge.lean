import WireMoments.Current

/-! The unmeasured labels are determined by currents and one base
point per cycle. No division is used in the reconstruction. -/
namespace WireMoments

variable {I K : Type*} {n : ℕ}
theorem anchor [AddCommGroup K] {P R : Equiv.Perm I} {base : Fin (n+1) → I}
    {x : I → K} (h : Hits P base)
    (e : arm R P x 0 = 0) (z : ∀ j, x (base j)=0) : x = 0 := by
  have step (i : I) : x (P i) = x i := by
    have t := congrFun e i
    simp only [arm,Pi.zero_apply,add_zero,sub_zero,sub_eq_zero] at t
    exact t.symm
  have travel (k : ℕ) (i : I) : x ((P^[k]) i) = x i := by
    induction k with
    | zero => rfl
    | succ k ih => rw [Function.iterate_succ_apply',step,ih]
  funext i
  obtain ⟨k,j,a⟩ := h i
  rw [← travel k i,a,z]
  rfl

namespace Stencil
variable [Fintype I] [CommRing K] (p : Stencil I n) {x y v : I → K}

theorem middle (hx : arm p.R p.W x v = 0) (hy : arm p.twist p.S y v = 0)
    (alpha : cur p.R v (p.A 0) = 0)
    (h0 : v p.a=0) (h1 : v p.b=0) (h2 : v p.c=0)
    (a : ∀ j : Fin (n+1), v (p.A j.val) = 0) : v = 0 := by
  have av (i : ℕ) (h : i≤n) : v (p.A i)=0 := a ⟨i, by omega⟩
  have ac (i : ℕ) (h : i≤n) : cur p.R v (p.A i)=0 := by
    rw [p.lift_current hx hy i h,alpha,mul_zero]
  have bc (i : ℕ) (h : i≤n) : v (p.B i) = 0 := by
    induction i with
    | zero =>
      have t := ac n le_rfl
      rw [cur,p.tail,sub_eq_zero] at t
      rw [← t,av n le_rfl]
    | succ i ih =>
      have t := (p.flow hx hy h).1
      rw [ac _ (by omega),cur,p.follow i h,sub_eq_zero] at t
      rw [← t,ih (by omega)]
  have cc (i : ℕ) (h : i<n) : v (p.C i) = 0 := by
    have t := ac i (by omega)
    rw [cur,(p.link i h).1,sub_eq_zero] at t
    rw [← t,av i (by omega)]
  funext e
  rcases p.labels e with rfl|rfl|rfl|⟨i,h,rfl⟩|⟨i,h,rfl⟩|⟨i,h,rfl⟩
  · exact h0
  · exact h1
  · exact h2
  · exact av i h
  · exact bc i h
  · exact cc i h

end Stencil
end WireMoments
