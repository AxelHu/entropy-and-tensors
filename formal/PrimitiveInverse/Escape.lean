import PrimitiveInverse.Represent

/-! All homogeneous sequences become finite polynomials in the
primitive coordinates. Escaping the old ideal gives a witness
supported on new coordinates only. -/
namespace PrimitiveInverse
open Set Filter Topology BiasSpectrum BiasSpectrum.Free
open scoped BigOperators Classical
noncomputable section

variable {κ : Type} [DecidableEq κ] {p : ℕ}
  {n : ℕ → κ → ℕ} {u : Ultrafilter ℕ} {s t : Finset κ}

namespace Frame
variable (B : Frame u p n t)

theorem generates (D : Finset B.Idx) (hs : s.Nonempty) (hst : s ⊆ t) :
    forms p n s ≤ B.built D s := by
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    apply le_trans (B.total ⟨s,hs⟩ hst)
    refine sup_le (Submodule.span_le.mpr ?_) (Submodule.span_le.mpr ?_)
    · rintro f (⟨_,h⟩|⟨a,b,g,h,ha,hb,hd,he,hg,hh,rfl⟩)
      · exact built_null h
      · change a ∪ b = s at he
        subst s
        have h₁ : a ⊂ a ∪ b := by
          obtain ⟨i,hi⟩ := hb
          exact ⟨Finset.subset_union_left,fun hm =>
            Finset.disjoint_right.mp hd hi (hm (Finset.mem_union_right _ hi))⟩
        have h₂ : b ⊂ a ∪ b := by
          obtain ⟨i,hi⟩ := ha
          exact ⟨Finset.subset_union_right,fun hm =>
            Finset.disjoint_left.mp hd hi (hm (Finset.mem_union_left _ hi))⟩
        exact built_mul (ih a h₁ ha (h₁.1.trans hst) hg)
          (ih b h₂ hb (h₂.1.trans hst) hh) hh hd
    · rintro _ ⟨j,rfl⟩
      exact built_atom (B:=B) ⟨⟨s,hs⟩,j⟩

variable {B} {D : Finset B.Idx} {f : Word p n}

theorem escape (ht : t.Nonempty) (hf : f ∈ forms p n t) (hn : f ∉ B.ideal D t) :
    ∃ P : B.Point → ZMod p, B.Cyl P ∧ B.Rule t P ∧
      (∀ᶠ r in u, ∀ x, f r x = P (B.sample r x)) ∧
      ∃ v : B.Point, (∀ j ∈ D, v j = 0) ∧ P v ≠ 0 := by
  obtain ⟨P,hP,hR,he,_,hd⟩ := B.generates D ht (Finset.Subset.refl t) hf
  refine ⟨P,hP,hR,he,?_⟩
  by_contra! hh
  have hz : B.drop D P = 0 := by
    funext r x
    exact hh (B.remove D (B.sample r x)) (fun j hj => if_pos hj)
  rw [hz,sub_zero] at hd
  exact hn hd

#print axioms escape

end Frame

end
end PrimitiveInverse
