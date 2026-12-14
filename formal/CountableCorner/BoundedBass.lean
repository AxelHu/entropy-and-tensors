import CountableCorner.Bass

/-! Bounded endomorphisms detect power stabilization and exclude
nonprincipal chain stalks. -/
namespace CountableCorner
open Submodule Finset
noncomputable section
universe u
variable {R : Type u} [CommRing R] {e : R}

open LayerCriterion Cardinal
variable {m I J : Ideal R} {p : R}
open Bass Power

lemma Approx.powers (h : Approx R) : RegularPowers R := by
  intro p
  let a := fun _ : ℕ => p
  obtain ⟨n,r,e⟩ := Bass.action a h
  let L := fromLabels (Bass.rows a) (fun i => Power.unitInv p ^ i) (by
    intro i
    simp only [Bass.rows,a,gen,map_smul,map_sub,Finsupp.linearCombination_single,one_smul]
    rw [Algebra.smul_def,pow_succ',←mul_assoc,show algebraMap R (S p) p * unitInv p = 1 from
      IsLocalization.Away.mul_invSelf p,one_mul,sub_self])
  have t := congrArg L e
  rw [map_smul,Algebra.smul_def] at t
  change L (v _ 0) = aMap p (p*r) * L (v _ 0) at t
  simp only [L,fromLabels_val,pow_zero,mul_one] at t
  have eq : aMap p (p*r) = aMap p 1 := by rw [map_one];exact t.symm
  obtain ⟨⟨_,i,rfl⟩,k⟩ := (IsLocalization.eq_iff_exists (Submonoid.powers p) (S p)).mp eq
  change p^i * (p*r) = p^i * 1 at k
  exact ⟨i,r,by rw [pow_succ,mul_assoc,k,mul_one]⟩

lemma Approx.principal (h : Approx R) (hm : m.IsPrime) (k : ChainAt m) :
    Principal m := by
  by_contra n
  have bad : ¬FieldAt m := by
    intro e
    exact n ⟨0,m.zero_mem,fun r hr => by simpa [Div,GermZero] using e r hr⟩
  unfold FieldAt at bad
  push Not at bad
  obtain ⟨z,hz,nz⟩ := bad
  have u (x : ↥m) : ∃ a ∈ m, ∃ y : ↥m, x.val = a*y.val := by
    obtain ⟨a,ha,b,hb,g⟩ := factor hm h.powers k n x.property
    exact ⟨a,ha,⟨b,hb⟩,g⟩
  choose coeff mem iter g using u
  let seq : ℕ → ↥m := Nat.rec ⟨z,hz⟩ (fun _ x => iter x)
  let a := fun i => coeff (seq i)
  obtain ⟨i,r,e⟩ := Bass.action a h
  let L := fromLabels (Bass.rows a) (fun i => (seq i).val) (by
    intro j
    simp only [Bass.rows,gen,map_smul,map_sub,Finsupp.linearCombination_single,one_mul,smul_eq_mul]
    exact sub_eq_zero.mpr (g (seq j)))
  have t := congrArg L e
  rw [map_smul,smul_eq_mul] at t
  change L (v _ 0) = a i * r * L (v _ 0) at t
  simp only [L,fromLabels_val] at t
  exact nz ⟨1-a i*r,minus hm (m.mul_mem_right _ (mem _)),by rw [sub_mul,one_mul];exact sub_eq_zero.mpr t⟩
end
end CountableCorner
