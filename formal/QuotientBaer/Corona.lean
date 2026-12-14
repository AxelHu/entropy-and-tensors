import QuotientBaer.Coherent

/-! Any infinite orthogonal row in a countably self-injective ring
witnesses failure at the next cardinal, already in the quotient by its
own direct sum. The Boolean interpolation uses no regularity of R. -/
namespace QuotientBaer
open LayerCriterion CountableCorner Submodule Cardinal
noncomputable section
universe u
variable {R : Type u} [CommRing R] {κ : Cardinal.{u}} {I J m : Ideal R}
    {U : Submodule R (R × R)}


namespace Clash
open Filter Classical
variable {H : Ideal R} {X Y : Set R} {x y : R} {e : ℕ → R}


lemma gone (p : Parcel e) {x : R} (w : x ∈ base e) : ∀ᶠ i in atTop, e i*x=0 := by
  induction w using Submodule.span_induction with
  | mem x h =>
    obtain ⟨j,rfl⟩ := h
    exact (eventually_gt_atTop j).mono fun i t => p.disj _ _ t.ne.symm
  | zero => simp
  | add x y _ _ h g => exact (h.and g).mono fun i a => by rw [mul_add,a.1,a.2,zero_add]
  | smul r x _ h => exact h.mono fun i a => by rw [smul_eq_mul,mul_left_comm,a,mul_zero]

lemma cost (x y : Gap.S → R) :
    Size (rows (Set.range x) (Set.range y)) ℵ₁ := by
  unfold rows
  rw [←Set.range_comp,←Set.range_comp]
  refine ⟨_,?_,rfl⟩
  apply le_trans (mk_union_le _ _)
  exact (add_le_add (grid_size _) (grid_size _)).trans
    (Cardinal.add_eq_self aleph0_lt_aleph_one.le).le

lemma left_at {x t : R} {a : Gap.S} (h : Mark e (left a) x)
    {n j : ℕ} (g : Gap.A a n j)
    (u : e (Nat.pair n j)*(x-x*t)=0) : e (Nat.pair n j) = e (Nat.pair n j)*t := by
  have i : left a (Nat.pair n j) := by simpa [left] using g
  rwa [mul_sub,←mul_assoc,h,if_pos i,sub_eq_zero] at u

lemma right_at {x t : R} {a : Gap.S} (h : Mark e (right a) x)
    {n j : ℕ} (g : Gap.B a n j)
    (u : e (Nat.pair n j)*(0-x*t)=0) : e (Nat.pair n j)*t=0 := by
  have i : right a (Nat.pair n j) := by simpa [right] using g
  rwa [mul_sub,←mul_assoc,h,if_pos i,mul_zero,zero_sub,neg_eq_zero] at u

theorem corona (h : CountablySelfInjective R) (p : Parcel e)
    (n : ∀ i, e i ≠ 0) : ¬ SI (R ⧸ base e) ℵ₁ := by
  intro v
  have b := baer_iff.mpr h
  let y := fun a => (masks b p a).y
  choose x l j using fun a => inner b p (masks b p a).l
  have k : Set.range x ⊆ inside (base e) (Set.range y) := by
    rintro _ ⟨a,rfl⟩
    refine ⟨(masks b p a).x,?_,j _⟩
    rintro _ ⟨c,rfl⟩
    exact mutually b p a c
  obtain ⟨t,u⟩ := v.solve_at (cost x y) (consistent k)
  have w (a : Gap.S) : ∀ᶠ i in atTop,
      e i*(x a-x a*t)=0 ∧ e i*(0-y a*t)=0 :=
    (gone p (u (x a,x a) (subset_span (.inl ⟨_,Set.mem_range_self a,rfl⟩)))).and
      (gone p (u (y a,0) (subset_span (.inr ⟨_,Set.mem_range_self a,rfl⟩))))
  choose f a using fun i => eventually_atTop.mp (w i)
  obtain ⟨i,c,z,r,o,m,g,d⟩ := Gap.hit f
  have l' := left_at (l i) g (a i _ (o.trans (Nat.left_le_pair z r))).1
  have r' := right_at (masks b p c).r d (a c _ (m.trans (Nat.left_le_pair z r))).2
  exact n _ (l'.trans r')

#print axioms corona

end Clash
end
end QuotientBaer
