import CountableCorner.Mask
import LayerCriterion.Parameter

/-! From finitely many maximal ideals to projectors. -/
namespace CountableCorner
open LayerCriterion
noncomputable section
variable {R : Type*} [CommRing R] {m : Ideal R}

lemma shrink (d : RegularPowers R) (hm : m.IsMaximal) {F : Set (Ideal R)}
    (f : F.Finite) (k : ∀ n ∈ F, n.IsMaximal) :
    ∃ e : R, Off m e ∧ ∀ n ∈ F, n ≠ m → e ∈ n := by
  induction F,f using Set.Finite.induction_on with
  | empty => exact ⟨1,⟨hm.isPrime.one_notMem,one_mul _⟩,by simp⟩
  | @insert n s _ _ ih =>
    obtain ⟨e,he,q⟩ := ih (fun j l => k j (Set.mem_insert_of_mem n l))
    by_cases h : n = m
    · exact ⟨e,he,fun j t v => q j ((Set.mem_insert_iff.mp t).resolve_left
        (fun g => v (g.trans h))) v⟩
    obtain ⟨u,hu,p⟩ := opposite d hm (k n (Set.mem_insert n s)) h
    refine ⟨u*e,⟨hm.isPrime.mul_notMem hu.1 he.1,by rw [mul_mul_mul_comm,hu.2,he.2]⟩,?_⟩
    intro j l v
    rcases Set.mem_insert_iff.mp l with rfl|l
    · exact Ideal.mul_mem_right _ _ p
    exact j.mul_mem_left _ (q j l v)

lemma projected (d : RegularPowers R) (f : (Gap.Maxs R).Finite) (hm : m.IsMaximal) :
    Nonempty (Component m) := by
  obtain ⟨e,he,l⟩ := shrink d hm f (fun _ h => h.1)
  refine ⟨⟨e,he.1,he.2,?_⟩⟩
  intro r hr
  let J := Ideal.span ({r} : Set R) ⊔ Ideal.span ({1-e} : Set R)
  have h : J = ⊤ := by
    by_contra v
    obtain ⟨n,hn,t⟩ := Ideal.exists_le_maximal _ v
    have ne : n ≠ m := by
      intro eq
      apply hr
      rw [←eq]
      exact t (Submodule.mem_sup_left (Ideal.mem_span_singleton.mpr dvd_rfl))
    have en := l n ⟨hn,True.intro,hn.isPrime.one_notMem⟩ ne
    exact minus hn.isPrime en (t (Submodule.mem_sup_right (Ideal.mem_span_singleton.mpr dvd_rfl)))
  obtain ⟨x,hx,y,hy,u⟩ := Submodule.mem_sup.mp (show (1:R) ∈ J by rw [h];trivial)
  obtain ⟨b,hb⟩ := Ideal.mem_span_singleton.mp hy
  have w : e = e*x := by
    calc
      _ = e*(x+y) := by rw [u,mul_one]
      _ = e*x := by rw [hb,mul_add,←mul_assoc,mul_sub,mul_one,he.2,sub_self,zero_mul,add_zero]
  rw [w]
  exact dvd_mul_of_dvd_right (Ideal.mem_span_singleton.mp hx) _

end
end CountableCorner
