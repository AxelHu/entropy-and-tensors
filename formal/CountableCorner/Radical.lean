import CountableCorner.Needle

/-! Gluing local generators, then encoding every subideal of the
nilradical by a finite tuple of levels. -/
namespace CountableCorner
open Submodule Finset
noncomputable section
universe u
variable {R : Type u} [CommRing R] {e : R}

open LayerCriterion Cardinal
variable {m I J : Ideal R} {p : R}

lemma LocalData.spot (h : LocalData R) (m : Bad R) :
    ∃ q : R, q ∈ nilradical R ∧ (∀ r ∈ m.val, Div m.val q r) ∧
      ∀ n : Ideal R, n.IsMaximal → n ≠ m.val → GermZero n q := by
  obtain ⟨p,hp,k⟩ := h.principal m.val m.property.1
  obtain ⟨q,u,w,_,z⟩ := needle h.powers h.exceptions m.property.1 hp
  exact ⟨q,u,fun r hr => local_trans m.property.1.isPrime w (k r hr),z⟩

lemma LocalData.generator (h : LocalData R) : ∃ p : R, p ∈ nilradical R ∧
    ∀ m : Ideal R, m.IsMaximal → ∀ r ∈ m, Div m p r := by
  classical
  letI := h.exceptions.fintype
  choose q u v w using h.spot
  let p := ∑ i, q i
  refine ⟨p,(nilradical R).sum_mem (fun i _ => u i),?_⟩
  intro m hm r hr
  by_cases a : FieldAt m
  · obtain ⟨s,ns,g⟩ := a r hr
    exact ⟨s,ns,by rw [g];exact dvd_zero _⟩
  let i : Bad R := ⟨m,hm,a,hm.isPrime.one_notMem⟩
  have z : p - q i ∈ vanished m hm.isPrime R := by
    unfold p
    rw [←Finset.sum_erase_eq_sub (Finset.mem_univ i)]
    apply Submodule.sum_mem
    intro j hj
    exact w j m hm (fun k => (Finset.mem_erase.mp hj).1 (Subtype.ext k.symm))
  obtain ⟨s,ns,b⟩ := z
  rw [smul_eq_mul,mul_sub,sub_eq_zero] at b
  exact local_trans hm.isPrime (show Div m p (q i) from ⟨s,ns,by rw [←b];exact dvd_mul_left _ _⟩)
    (v i r hr)

lemma LocalData.nil (h : LocalData R) : ∃ p : R, Ideal.span {p} = nilradical R := by
  obtain ⟨p,t,k⟩ := h.generator
  refine ⟨p,le_antisymm ((Ideal.span_singleton_le_iff_mem _).mpr t) ?_⟩
  intro x hx
  apply belongs_all
  intro m hm
  obtain ⟨s,ns,g⟩ := k m hm x (nil_small hm.isPrime hx)
  exact ⟨s,ns,Ideal.mem_span_singleton.mpr g⟩

lemma LocalData.small (h : LocalData R) : (NilIdeals R).Finite := by
  obtain ⟨p,t,k⟩ := h.generator
  obtain ⟨n,c⟩ := mem_nilradical.mp t
  letI := h.exceptions.to_subtype
  let a := fun m : Bad R => ordered h.powers m.property.1.isPrime
    (nil_small m.property.1.isPrime t) (k _ m.property.1)
  let D : NilIdeals R → Bad R → Fin (n+1) := fun I m =>
    ⟨(a m).level I.val,Nat.lt_succ_of_le ((a m).least _ ⟨1,(a m).prime.one_notMem,
      by rw [c,mul_zero];exact I.val.zero_mem⟩)⟩
  have le (I J : NilIdeals R) (d : D I = D J) : I.val ≤ J.val := by
    intro x hx
    apply belongs_all
    intro m hm
    by_cases b : FieldAt m
    · obtain ⟨s,ns,u⟩ := b x (nil_small hm.isPrime (I.property hx))
      exact ⟨s,ns,by rw [u];exact J.val.zero_mem⟩
    let i : Bad R := ⟨m,hm,b,hm.isPrime.one_notMem⟩
    exact (a i).read I.val hx (le_of_eq (congrArg Fin.val (congrFun d.symm i)))
  exact Set.finite_coe_iff.mp (Finite.of_injective D (fun I J d =>
    Subtype.ext (le_antisymm (le I J d) (le J I d.symm))))

end
end CountableCorner
