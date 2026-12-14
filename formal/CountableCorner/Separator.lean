import CountableCorner.Partition
import CountableCorner.Overlap
import CountableCorner.Cyclic

/-! Countable pasting separates annihilator ideals in both directions. -/
namespace CountableCorner
open Submodule Finset
noncomputable section
universe u
variable {R : Type u} [CommRing R] {e : R}

variable {A : Type u} [AddCommGroup A] [Module R A]

lemma cg_bot : CG (⊥ : Submodule R A) := by
  simpa using cg_span (R := R) (S := (∅ : Set A)) Set.countable_empty

namespace RegularOn
variable (h : RegularOn e) (k : Paste R)
include h k

lemma compare {x y : A} (p : CP R A) (ex : e • x = x) (ey : e • y = y) :
    ∃ t : R, (∀ r : R, r • x = 0 → (r*t) • y = 0) ∧
      (∀ r : R, r • y = 0 → (r*(1-t)) • x = 0) := by
  classical
  let I := overlap (⊥ : Submodule R A) x
  let J := overlap (⊥ : Submodule R A) y
  have u := h.overlap_cg p cg_bot x
  have v := h.overlap_cg p cg_bot y
  rw [ex] at u
  rw [ey] at v
  obtain ⟨c,hc⟩ := u
  obtain ⟨d,hd⟩ := v
  obtain ⟨a,q⟩ := ((Set.countable_range c).union (Set.countable_range d)).exists_eq_range
    (Set.range_nonempty c |>.mono Set.subset_union_left)
  obtain ⟨b,z,hb,w⟩ := h.partition a
  have choice (i : ℕ) : b i ∈ I ∨ b i ∈ J := by
    obtain ⟨r,hr⟩ := hb i
    rw [hr,mul_comm]
    have g : a i ∈ Set.range c ∪ Set.range d := q.symm ▸ Set.mem_range_self i
    rcases g with g|g
    · exact .inl (I.mul_mem_left r (by unfold I;rw [←hc];exact subset_span g))
    exact .inr (J.mul_mem_left r (by unfold J;rw [←hd];exact subset_span g))
  let B := Ideal.span (Set.range b)
  have le : I ⊔ J ≤ Submodule.comap (LinearMap.toSpanSingleton R R e) B := by
    unfold I J
    rw [←hc,←hd,←span_union,q]
    apply Submodule.span_le.mpr
    rintro _ ⟨i,rfl⟩
    change a i * e ∈ B
    rw [mul_comm];exact w i
  obtain ⟨t,ht⟩ := k b z (fun i => if b i ∈ I then 0 else 1)
  have lt : B ≤ Submodule.comap (LinearMap.toSpanSingleton R R t) J := by
    apply Submodule.span_le.mpr
    rintro _ ⟨i,rfl⟩
    change b i * t ∈ J
    rw [ht]
    split
    · rw [mul_zero];exact J.zero_mem
    rename_i g
    rw [mul_one];exact (choice i).resolve_left g
  have rt : B ≤ Submodule.comap (LinearMap.toSpanSingleton R R (1-t)) I := by
    apply Submodule.span_le.mpr
    rintro _ ⟨i,rfl⟩
    change b i * (1-t) ∈ I
    rw [mul_sub,mul_one,ht]
    split
    · rename_i g
      rwa [mul_zero,sub_zero]
    rw [mul_one,sub_self];exact I.zero_mem
  refine ⟨t,fun r hr => ?_,fun r hr => ?_⟩
  · have a : (r * e * t) • y = 0 := lt (le (Submodule.mem_sup_left hr))
    rwa [mul_right_comm,mul_smul,ey] at a
  have a : (r * e * (1-t)) • x = 0 := rt (le (Submodule.mem_sup_right hr))
  rwa [mul_right_comm,mul_smul,ex] at a

end RegularOn
end
end CountableCorner
