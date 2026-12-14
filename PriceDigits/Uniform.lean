import PriceDigits.Threshold

/-! A top-degree survivor has constant nonzero coefficients on the generated subgroup. -/
noncomputable section
namespace PriceDigits
open MatchTPP Multiplicative

variable {J W : Type*} [Fintype J] [LinearOrder J] [AddCommGroup W]
  {p : ℕ} [Fact p.Prime] {n : ℕ} {g : J → W} {w : J → ℝ}

omit [LinearOrder J] in
lemma in_support {m : ℕ} {x : W} {a : J → ℕ}
    (nz : (prod (AddMonoidAlgebra.of (ZMod m) W) g a).coeff x ≠ 0) :
    ∃ b : J → ℕ, b ≤ a ∧ ∑ i, b i • g i = x := by
  classical
  let I := (j : J) × Fin (a j)
  let f : I → W := fun i => g i.1
  let δ := AddMonoidAlgebra.of (ZMod m) W
  have eq : prod δ g a = ∏ i, inc δ (f i) := by
    rw [Fintype.prod_sigma]
    simp [prod,f]
  rw [eq] at nz
  simp only [inc,sub_eq_add_neg] at nz
  rw [Fintype.prod_add] at nz
  simp only [AddMonoidAlgebra.coeff_sum,Finsupp.finset_sum_apply] at nz
  obtain ⟨s,_,ns⟩ := Finset.exists_ne_zero_of_sum_ne_zero nz
  have val : ∑ i ∈ s, f i = x := by
    by_contra ne
    rw [← map_prod,← ofAdd_sum,Finset.prod_const,neg_one_pow_eq_ite] at ns
    have z : (δ (ofAdd (∑ i ∈ s, f i))).coeff x = 0 := by
      change AddMonoidAlgebra.single (∑ i ∈ s, f i) (1 : ZMod m) x = 0
      rw [AddMonoidAlgebra.single_apply,if_neg ne]
    split at ns
    · exact ns (by rw [mul_one,z])
    · exact ns (by rw [mul_neg_one,AddMonoidAlgebra.coeff_neg,Finsupp.neg_apply,z,neg_zero])
  let S := fun i => s.filter (fun j => j.1 = i)
  refine ⟨fun i => (S i).card,?_,?_⟩
  · intro i
    have le : S i ⊆ Finset.univ.image (fun u : Fin (a i) => (⟨i,u⟩ : I)) := by
      rintro ⟨k,t⟩ hk
      have he : k = i := (Finset.mem_filter.mp hk).2
      subst i
      exact Finset.mem_image.mpr ⟨t,Finset.mem_univ _,rfl⟩
    exact (Finset.card_le_card le).trans (Finset.card_image_le.trans (by simp))
  · rw [← s.sum_fiberwise (fun i => i.1) f] at val
    refine Eq.trans (Finset.sum_congr rfl ?_) val
    intro j _
    rw [← Finset.sum_const]
    exact Finset.sum_congr rfl fun i hi => congrArg g (Finset.mem_filter.mp hi).2.symm

theorem flat {m : ℕ} {a : J → ℕ} (h : Survives m g a)
    (maximal : ∀ i, ¬ Survives m g (a + bump i 1)) :
    ∃ c : ZMod m, c ≠ 0 ∧ ∀ x ∈ AddSubgroup.closure (Set.range g),
      (prod (AddMonoidAlgebra.of (ZMod m) W) g a).coeff x = c := by
  let δ := AddMonoidAlgebra.of (ZMod m) W
  let A := prod δ g a
  have fix (x : W) (hx : x ∈ AddSubgroup.closure (Set.range g)) : δ (ofAdd x) * A = A := by
    induction hx using AddSubgroup.closure_induction with
    | mem x hx =>
      obtain ⟨j,rfl⟩ := hx
      have tt : prod δ g (a + bump j 1) = 0 := not_not.mp (maximal j)
      rw [prod_add,prod_bump,pow_one,inc,mul_sub,mul_one,mul_comm] at tt
      exact sub_eq_zero.mp tt
    | zero => simp
    | add x y _ _ hx hy => rw [ofAdd_add,map_mul,mul_assoc,hy,hx]
    | neg x _ hx =>
      calc
        δ (ofAdd (-x)) * A = δ (ofAdd (-x)) * (δ (ofAdd x) * A) := by rw [hx]
        _ = A := by rw [← mul_assoc,← map_mul,← ofAdd_add,neg_add_cancel,ofAdd_zero,
          map_one,one_mul]
  have e (x : W) (hx : x ∈ AddSubgroup.closure (Set.range g)) : A.coeff x = A.coeff 0 := by
    calc
      A.coeff x = (AddMonoidAlgebra.single x 1 * A).coeff x :=
        congrArg (fun y : Alg m W => y.coeff x) (fix _ hx).symm
      _ = (1:ZMod m) * A.coeff (-x+x) := AddMonoidAlgebra.single_mul_apply A 1 x x
      _ = A.coeff 0 := by rw [neg_add_cancel,one_mul]
  refine ⟨_,?_,e⟩
  intro z
  apply h
  change A = 0
  ext x
  by_cases zero : A.coeff x = 0
  · simpa using zero
  obtain ⟨b,_,rfl⟩ := in_support (a:=a) (g:=g) zero
  have hh : ∑ i, b i • g i ∈ AddSubgroup.closure (Set.range g) := by
    apply AddSubgroup.sum_mem
    intro i _
    apply AddSubgroup.nsmul_mem
    exact AddSubgroup.subset_closure ⟨i,rfl⟩
  exact (zero ((e _ hh).trans z)).elim

theorem tiling (pos : ∀ i, 0 < w i) (hn : 0 < n) (ann : ∀ i, (p^n) • g i = 0)
    (x : W) (hx : x ∈ AddSubgroup.closure (Set.range g)) :
    ∃! b : J → ℕ, b ≤ greedy p n g w ∧ ∑ i, b i • g i = x := by
  let δ := AddMonoidAlgebra.of (ZMod p) W
  letI : CharP (Alg p W) p := MatchTPP.charP
  let a := greedy p n g w
  have fg : Survives p g a := by
    have t := survive p (repeat_free g a (box pos ann).free)
    rw [Fintype.prod_sigma] at t
    intro bad
    simp [prod] at bad
    simp [bad] at t
  have last (i : J) : ¬ Survives p g (a + bump i 1) := by
    intro h
    have l := upper δ pos hn ann (a+bump i 1) h
    rw [cost_add,cost_bump,one_smul] at l
    exact (lt_add_of_pos_right (cost w a) (pos i)).not_ge l
  obtain ⟨c,nc,hc⟩ := flat fg last
  obtain ⟨b,le,eq⟩ := in_support (a:=a) (g:=g) ((hc x hx).trans_ne nc)
  exact ⟨b,⟨le,eq⟩,fun d hd => box pos ann _ _ hd.1 le (hd.2.trans eq.symm)⟩

end PriceDigits
