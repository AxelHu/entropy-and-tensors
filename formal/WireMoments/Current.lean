import WireMoments.Stencil

/-! Kirchhoff relations for one stage and their exact amplification. -/
namespace WireMoments.Stencil

variable {I K : Type*} [Fintype I] {n : ℕ} (p : Stencil I n)

abbrev twist : Equiv.Perm I := p.T.trans p.R
section
variable [AddCommGroup K] {x y v : I → K}

theorem mirror {i : ℕ} (h : i<n) :
    cur p.R v (p.C i) = -cur p.R v (p.A i) := by
  unfold cur
  rw [(p.link i h).1,(p.link i h).2,neg_sub]

theorem flow (hx : arm p.R p.W x v = 0) (hy : arm p.twist p.S y v = 0)
    {i : ℕ} (h : i<n) :
    cur p.R v (p.B i) = cur p.R v (p.A i) ∧
      cur p.R v (p.A (i+1)) = -(cur p.R v (p.A i) + cur p.R v (p.A i)) := by
  have t : cur p.R v (p.A i) + cur p.R v (p.B i) + cur p.R v (p.A (i+1)) = 0 ∧
      cur p.R v (p.B i) + cur p.R v (p.C i) = 0 := by
    rcases p.side i h with ⟨a,b⟩|⟨a,b⟩
    · refine ⟨?_,segment hx b⟩
      simpa only [cur,twist,Equiv.trans_apply,p.ta i (by omega),p.tb i (by omega),
        p.ta (i+1) h] using triangle hy a
    · refine ⟨triangle hx a,?_⟩
      simpa only [cur,twist,Equiv.trans_apply,p.tb i (by omega),p.tc i h] using segment hy b
  rw [p.mirror h,← sub_eq_add_neg,sub_eq_zero] at t
  have ht := t.1
  rw [t.2,add_comm,add_eq_zero_iff_eq_neg] at ht
  exact ⟨t.2,ht⟩

end

variable [CommRing K] {x y v : I → K}

theorem lift_current (hx : arm p.R p.W x v = 0) (hy : arm p.twist p.S y v = 0)
    (i : ℕ) (h : i≤n) : cur p.R v (p.A i) = (-2)^i * cur p.R v (p.A 0) := by
  induction i with
  | zero => simp
  | succ i ih =>
    rw [(p.flow hx hy h).2,ih (by omega),pow_succ]
    ring

theorem input : cur p.R v p.s = (-1)^n * cur p.R v (p.A 0) := by
  rcases p.entry with ⟨e,h⟩|⟨o,h⟩
  · rw [h,e.neg_one_pow,one_mul]
  · have hn : 0<n := by obtain ⟨k,hk⟩ := o; omega
    rw [h,o.neg_one_pow,neg_one_mul,p.mirror hn]

end WireMoments.Stencil
