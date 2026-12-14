import QuotientBaer.Critical
import CountableCorner.Partition

/-! On the field part use only patching on a disjoint family of
idempotents; nothing about the ideal giving the quotient is assumed. -/
namespace QuotientBaer
open LayerCriterion CountableCorner Submodule Cardinal
noncomputable section
universe u
variable {R : Type u} [CommRing R] {κ : Cardinal.{u}} {I J m : Ideal R}
    {U : Submodule R (R × R)} {a b e : R}


lemma read_scalar {x : R} (h : ∀ z ∈ U, e*(z.2-z.1*x) ∈ I) :
    e ∈ scaleSet I U := by
  exact ⟨e*x,fun z hz => by rw [mul_assoc,mul_comm x,←mul_sub];exact h z hz⟩

lemma read_list (z : ℕ → R × R) {x : R} (h : ∀ i, e*((z i).2-(z i).1*x) ∈ I) :
    e ∈ scaleSet I (span R (Set.range z)) := by
  apply read_scalar (x := x)
  intro y hy
  induction hy using Submodule.span_induction with
  | mem y l =>
    obtain ⟨i,rfl⟩ := l
    exact h i
  | zero => simp
  | add y w _ _ f g =>
    rw [Prod.snd_add,Prod.fst_add,add_mul,add_sub_add_comm,mul_add]
    exact I.add_mem f g
  | smul r y _ f =>
    rw [Prod.smul_snd,Prod.smul_fst,smul_eq_mul,smul_eq_mul,mul_assoc,←mul_sub,mul_left_comm]
    exact I.mul_mem_left _ f

lemma regular (h : RegularOn e) (b : Paste R) (g : CG U)
    (c : Consistent I U) : e ∈ scaleSet I U := by
  obtain ⟨z,rfl⟩ := g
  have a (i) : z i ∈ span R (Set.range z) := subset_span (Set.mem_range_self i)
  obtain ⟨p,q,s,d⟩ := h.partition (fun i => (z i).1)
  choose r w using s
  obtain ⟨t,l⟩ := b p q (fun i => r i*(z i).2)
  apply read_list z (x := t)
  intro j
  let V := span R (Set.range z)
  have u (i) : p i*((z j).2-(z j).1*t) ∈ I := by
    have f : p i*(z j).2 - (z j).1*r i*(z i).2 ∈ I := by
      apply c _ (V.sub_mem (V.smul_mem (p i) (a j)) (V.smul_mem ((z j).1*r i) (a i)))
      change p i*(z j).1-(z j).1*r i*(z i).1 ∈ I
      rw [w,show (z i).1*r i*(z j).1=(z j).1*r i*(z i).1 by ring,sub_self]
      exact I.zero_mem
    have y := I.mul_mem_left (p i) f
    rw [mul_sub,←mul_assoc,q.square,show p i*((z j).1*r i*(z i).2)=(z j).1*
      (p i*(r i*(z i).2)) by ring,←l] at y
    rw [mul_sub,mul_left_comm (p i) (z j).1];exact y
  have n (v : R) (hv : v ∈ Ideal.span (Set.range p)) : v*((z j).2-(z j).1*t) ∈ I := by
    induction hv using Submodule.span_induction with
    | mem v l =>
      obtain ⟨i,rfl⟩ := l
      exact u i
    | zero => simp
    | add _ _ _ _ f g => rw [add_mul];exact I.add_mem f g
    | smul r _ _ f => rw [smul_eq_mul,mul_assoc];exact I.mul_mem_left _ f
  obtain ⟨v,hv⟩ := h.div (z j).1
  let y := e*(z j).1*v
  have hy : y ∈ Ideal.span (Set.range p) := Ideal.mul_mem_right _ _ (d j)
  have r : (e-y)*(z j).1=0 := by
    change (e-e*(z j).1*v)*(z j).1=0
    rw [sub_mul,show e*(z j).1*v*(z j).1=(z j).1*v*(e*(z j).1) by ring,
      ←hv,sub_self]
  have f : (e-y)*(z j).2 ∈ I := c _ (V.smul_mem (e-y) (a j))
    (show (e-y)*(z j).1 ∈ I by rw [r];exact I.zero_mem)
  have k := I.add_mem f (n y hy)
  convert k using 1
  linear_combination -t*r

end
end QuotientBaer
