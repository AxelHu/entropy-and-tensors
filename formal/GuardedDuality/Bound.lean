import GuardedDuality.Formulas
import GuardedDuality.Witness

/-! # A single finite certificate for two strict gaps

No approximation to the dealer's access equations is allowed.
All errors are additive bounds on the recovered main profile.
-/
namespace GuardedDuality
open SecretForcing Point

lemma backward_bound (u v : Profile) (w δ : ℝ)
    (bnd : ∀ S, |u S - w * v S| ≤ δ) :
    backward u ≤ w * backward v + 22 * δ := by
  unfold backward
  linarith only [(abs_le.mp (bnd {a,d,e})).2,
    (abs_le.mp (bnd {b,d,e})).2,
    (abs_le.mp (bnd {c,d,e})).2,
    (abs_le.mp (bnd {a,c,e})).2,
    (abs_le.mp (bnd {a,b,e})).2,
    (abs_le.mp (bnd {a,c,d})).2,
    (abs_le.mp (bnd {a,b,d})).2,
    (abs_le.mp (bnd {b,c,d,e})).1,
    (abs_le.mp (bnd {a,e})).1,
    (abs_le.mp (bnd {a,d})).1,
    (abs_le.mp (bnd {a,b,c})).1,
    (abs_le.mp (bnd {a,b,d,e})).1,
    (abs_le.mp (bnd {a,c,d,e})).1,
    (abs_le.mp (bnd {d,e})).1]

lemma ingleton_bound (u v : Profile) (w δ : ℝ)
    (bnd : ∀ S, |u S - w * v S| ≤ δ) :
    ingleton u ≤ w * ingleton v + 10 * δ := by
  unfold ingleton
  linarith only [(abs_le.mp (bnd {b,d})).2,
    (abs_le.mp (bnd {b,e})).2,
    (abs_le.mp (bnd {b,d,e})).1,
    (abs_le.mp (bnd {c,d})).2,
    (abs_le.mp (bnd {c,e})).2,
    (abs_le.mp (bnd {c,d,e})).1,
    (abs_le.mp (bnd {b,c})).1,
    (abs_le.mp (bnd {d})).1,
    (abs_le.mp (bnd {e})).1,
    (abs_le.mp (bnd {d,e})).2]


variable {α : Type*} [Fintype α] {r : Rank α} {D E o : Set α} {f : Point → α}
    {q H : ℝ}

noncomputable def target (q : ℝ) : Profile := fun S => 20000 * Witness.h q S

omit [Fintype α] in
lemma recovered (s : Spec r D o f (target q) H 128) :
    ∀ S, |profile r f S - 20000 * Witness.h q S| ≤ 768 := by
  intro S
  have h := s.recover (by norm_num) S
  rw [show Fintype.card Point = 5 by decide] at h
  norm_num at h
  exact h

omit [Fintype α] in
theorem hom_gap (s : Spec r D o f (target q) H 128)
    (hq : 1 < q) (hQ : q ≤ 128) : ingleton (profile r f) < 0 := by
  linarith only [ingleton_bound _ _ _ _ (recovered s),Witness.ing_gap hq hQ]

omit [Fintype α] in
theorem no_common (s : Spec r D o f (target q) H 128)
    (hq : 1 < q) (hQ : q ≤ 128) : ¬ HasCommon r f :=
  fun h => (hom_gap s hq hQ).not_ge h.nonnegative

theorem dual_gap (inj : Function.Injective f) (hd : Disjoint (slots f Finset.univ) E)
    (s : Spec ((Dual.rank r).contract E) D o f (target q) H 128)
    (hq : 1 < q) (hQ : q ≤ 128) :
    mmrv (profile (r.contract (E ∪ slots f Finset.univ)ᶜ) f) < 0 := by
  rw [dual_test r f inj E hd]
  linarith only [backward_bound _ _ _ _ (recovered s),Witness.back_gap hq hQ]

theorem no_gluing (inj : Function.Injective f) (hd : Disjoint (slots f Finset.univ) E)
    (s : Spec ((Dual.rank r).contract E) D o f (target q) H 128)
    (hq : 1 < q) (hQ : q ≤ 128) :
    ¬ Glued (profile (r.contract (E ∪ slots f Finset.univ)ᶜ) f) :=
  fun h => (dual_gap inj hd s hq hQ).not_ge h.nonnegative

end GuardedDuality
