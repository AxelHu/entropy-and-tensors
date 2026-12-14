import CountableCorner.Separation

/-! Presenting a channel on an explicitly given countable set of generators. -/
namespace CountableCorner
open LayerCriterion Submodule
noncomputable section
variable {R I J : Type*} [CommRing R] {X : Type*} [AddCommGroup X] [Module R X]

def rel (r : J → I →₀ R) := span R (Set.range r)
abbrev Label (r : J → I →₀ R) := (I →₀ R) ⧸ rel r
abbrev q (r : J → I →₀ R) := (rel r).mkQ

abbrev gen (R : Type*) [CommRing R] (i : I) : I →₀ R := Finsupp.single i 1
abbrev v (r : J → I →₀ R) (i : I) := q r (gen R i)

lemma q_rel (r : J → I →₀ R) (j : J) : q r (r j) = 0 :=
  (Submodule.Quotient.mk_eq_zero _).mpr (subset_span (Set.mem_range_self j))

def fromLabels (r : J → I →₀ R) (a : I → X)
    (h : ∀ j, Finsupp.linearCombination R a (r j) = 0) : Label r →ₗ[R] X :=
  (rel r).liftQ (Finsupp.linearCombination R a) (by
    apply Submodule.span_le.mpr
    rintro _ ⟨j,rfl⟩
    exact h j)

@[simp] lemma fromLabels_val (r : J → I →₀ R) (a : I → X)
    (h : ∀ j, Finsupp.linearCombination R a (r j) = 0) (i : I) :
    fromLabels r a h (v r i) = a i := by
  change Finsupp.linearCombination R a (Finsupp.single i 1) = _
  simp

def eval {Y : Type*} [AddCommGroup Y] [Module R Y] (T : Bi R X Y)
    (x y : X) : Y := T (PT x y)

lemma eval_left {Y : Type*} [AddCommGroup Y] [Module R Y] (T : Bi R X Y) (y : X) :
    ∃ f : X →ₗ[R] Y, ∀ x, f x = eval T x y := by
  let L := T.toLinearMap (fun _ => y) false
  refine ⟨L,fun x => ?_⟩
  change T (Function.update _ false x) = _
  apply congrArg T
  funext i
  cases i <;> simp [PT]

lemma eval_right {Y : Type*} [AddCommGroup Y] [Module R Y] (T : Bi R X Y) (x : X) :
    ∃ f : X →ₗ[R] Y, ∀ y, f y = eval T x y := by
  let L := T.toLinearMap (fun _ => x) true
  refine ⟨L,fun y => ?_⟩
  change T (Function.update _ true y) = _
  apply congrArg T
  funext i
  cases i <;> simp [PT]

variable {Y : Type*} [AddCommGroup Y] [Module R Y] {p : X →ₗ[R] Y} {U : Bi R X Y}

lemma horizontal (h : Both p U) {x x' : X} (e : p x = p x') (y : X) :
    eval U x y = eval U x' y := by
  obtain ⟨f,hf⟩ := eval_left U y
  rw [← hf,← hf,← sub_eq_zero,← map_sub,hf]
  apply h _ false
  change p (x-x') = 0
  rw [map_sub,e,sub_self]

lemma vertical (h : Both p U) {y y' : X} (e : p y = p y') (x : X) :
    eval U x y = eval U x y' := by
  obtain ⟨f,hf⟩ := eval_right U x
  rw [← hf,← hf,← sub_eq_zero,← map_sub,hf]
  apply h _ true
  change p (y-y') = 0
  rw [map_sub,e,sub_self]

@[simp] lemma scale_left (U : Bi R X Y) (r : R) (x y : X) :
    eval U (r • x) y = r • eval U x y := by
  obtain ⟨f,hf⟩ := eval_left U y
  rw [← hf,← hf,map_smul]

@[simp] lemma scale_right (U : Bi R X Y) (r : R) (x y : X) :
    eval U x (r • y) = r • eval U x y := by
  obtain ⟨f,hf⟩ := eval_right U x
  rw [← hf,← hf,map_smul]

end
end CountableCorner
