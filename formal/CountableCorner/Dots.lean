import CountableCorner.Small

/-! Infinitely many non-field germs give infinitely many distinct
square-zero principal ideals. -/
namespace CountableCorner
open Submodule Finset
noncomputable section
universe u
variable {R : Type u} [CommRing R] {e : R}

open LayerCriterion Cardinal
variable {m I J : Ideal R} {p : R}

lemma Intrinsic.finite (h : Intrinsic R) : (Bad R).Finite := by
  by_contra n
  obtain ⟨e,w,u⟩ := disjoint _ h.powers n
  choose m hm j v using (fun i => show ∃ m : Ideal R, m.IsMaximal ∧ ¬FieldAt m ∧ e i ∉ m from u i)
  choose a ea sq ne using fun i => nilspot h.powers (hm i).isPrime (j i) ⟨v i,w.square i⟩
  let J := fun i => Ideal.span ({a i} : Set R)
  have k : Set.MapsTo J Set.univ (NilIdeals R) := by
    intro i _
    apply (Ideal.span_singleton_le_iff_mem _).mpr
    exact mem_nilradical.mpr ⟨2,by rw [pow_two,sq]⟩
  obtain ⟨i,_,l,_,d,q⟩ := Set.infinite_univ.exists_ne_map_eq_of_mapsTo k h.small
  obtain ⟨t,g⟩ := Ideal.mem_span_singleton.mp (show a i ∈ J l by
    rw [←q];exact Ideal.mem_span_singleton.mpr dvd_rfl)
  apply ne i
  calc
    _ = e i * (a l * t) := by rw [←g,ea]
    _ = 0 := by rw [←ea l,←mul_assoc,←mul_assoc,w.disj _ _ d,zero_mul,zero_mul]

lemma nil_small (hm : m.IsPrime) {x : R} (h : x ∈ nilradical R) : x ∈ m := by
  obtain ⟨n,k⟩ := mem_nilradical.mp h
  exact hm.mem_of_pow_mem n (by rw [k];exact m.zero_mem)

lemma nil_patch (d : RegularPowers R) (hm : m.IsPrime) {x : R} (h : x ∈ m) :
    ∃ e : R, Off m e ∧ e*x ∈ nilradical R := by
  obtain ⟨e,k,i,t⟩ := kill_pow d hm h
  exact ⟨e,k,mem_nilradical.mpr ⟨i+1,by
    rw [mul_pow,pow_succ e,pow_succ,←mul_assoc,mul_assoc _ e,t,mul_zero,zero_mul]⟩⟩

lemma Intrinsic.principal (h : Intrinsic R) (hm : m.IsPrime) : Principal m := by
  obtain ⟨p,t⟩ := h.generated
  refine ⟨p,nil_small hm (by rw [←t];exact Ideal.mem_span_singleton.mpr dvd_rfl),?_⟩
  intro r hr
  obtain ⟨e,u,v⟩ := nil_patch h.powers hm hr
  rw [←t] at v
  exact ⟨e,u.1,Ideal.mem_span_singleton.mp v⟩
end
end CountableCorner
