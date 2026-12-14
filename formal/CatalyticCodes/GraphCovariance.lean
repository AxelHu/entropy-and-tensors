import CatalyticCodes.CoordinateAction
import CatalyticCodes.GraphIsometry

/-! # Actual local basis changes and graph-star slice covariance -/

open scoped BigOperators
namespace CatalyticCodes.GraphCovariance

open ClosedStar GraphCoefficients CoordinateAction GraphIsometry

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) (i : V)
variable [∀ j, Fintype (G.neighborSet j)] [Fintype (Exterior G i)]
variable {A B : V → Type*} [∀ j, Fintype (A j)] [∀ j, Fintype (B j)]
variable [∀ j, DecidableEq (A j)] [∀ j, DecidableEq (B j)]

private noncomputable def part : Unit ⊕ (G.neighborSet i ⊕ Exterior G i) ≃ V := open Classical in
  { toFun := fun t => match t with
       | .inl _ => i
       | .inr (.inl j) => j.val
       | .inr (.inr j) => j.val
    invFun := fun j => if h : j = i then .inl () else if h' : G.Adj i j then
        .inr (.inl ⟨j,h'⟩) else .inr (.inr ⟨j,h,h'⟩)
    left_inv := by
      rintro (_|j|j)
      · simp
      · have hj : G.Adj i j.val := j.property
        simp [hj, (G.ne_of_adj hj).symm]
      · simp [j.property.1,j.property.2]
    right_inv := by
      intro j
      by_cases h : j = i
      · subst j; simp
      by_cases h' : G.Adj i j <;> simp [h,h'] }

noncomputable def inside (F : ∀ j, Matrix (B j) (A j) ℂ) :
    Matrix (StarWords G B i) (StarWords G A i) ℂ := open Classical in
  combine (F i) (kernel fun j : G.neighborSet i => F j.val)

noncomputable def outside (F : ∀ j, Matrix (B j) (A j) ℂ) :
    Matrix (ExteriorWords G B i) (ExteriorWords G A i) ℂ := open Classical in
  kernel fun j : Exterior G i => F j.val

omit [∀ j, Fintype (A j)] [∀ j, Fintype (B j)] [∀ j, DecidableEq (A j)] [∀ j, DecidableEq (B j)] in
private theorem kernel_split (F : ∀ j, Matrix (B j) (A j) ℂ)
    (b : StarWords G B i) (e : ExteriorWords G B i)
    (a : StarWords G A i) (d : ExteriorWords G A i) :
    kernel F (joinStar G B i b.1 b.2 e) (joinStar G A i a.1 a.2 d) =
      inside G i F b a * outside G i F e d := by
  classical
  rw [kernel_apply, ← Equiv.prod_comp (part G i)]
  simp [Fintype.prod_sum_type, part, inside, outside, mul_assoc]

/-- The flattening of a global coefficient array uses every exterior word
as an independent column, in the chosen star coordinates. -/
noncomputable def flatten (f : Words A → ℂ) :
    Matrix (StarWords G A i) (ExteriorWords G A i) ℂ :=
  fun a e => f (joinStar G A i a.1 a.2 e)

omit [∀ j, DecidableEq (A j)] [∀ j, DecidableEq (B j)] in
theorem change_flatten (F : ∀ j, Matrix (B j) (A j) ℂ) (f : Words A → ℂ) :
    flatten G i ((kernel F).mulVec f) =
      inside G i F * flatten G i f * (outside G i F).transpose := by
  classical
  rw [flatten_kernel]
  ext b e
  change (∑ w : Words A, kernel F (joinStar G B i b.1 b.2 e) w * f w) = _
  rw [← Equiv.sum_comp (starCoordinates G A i).symm]
  change (∑ t : StarWords G A i × ExteriorWords G A i,
    kernel F (joinStar G B i b.1 b.2 e) (joinStar G A i t.1.1 t.1.2 t.2) *
      f (joinStar G A i t.1.1 t.1.2 t.2)) = _
  apply Finset.sum_congr rfl
  intro t _
  rw [kernel_split]
  rfl

omit [Fintype V] [Fintype (Exterior G i)] [∀ j, Fintype (A j)] [∀ j, DecidableEq (B j)] in
theorem inverse_inside (F : ∀ j, Matrix (B j) (A j) ℂ)
    (H : ∀ j, Matrix (A j) (B j) ℂ) (h : ∀ j, H j * F j = 1) :
    inside G i H * inside G i F = 1 := by
  classical
  unfold inside
  rw [combine_mul, h, kernel_left_inv _ _ (fun j => h j.val), combine_one]

omit [Fintype V] [∀ j, Fintype (G.neighborSet j)] [∀ j, Fintype (A j)] [∀ j, DecidableEq (B j)] in
theorem inverse_outside (F : ∀ j, Matrix (B j) (A j) ℂ)
    (H : ∀ j, Matrix (A j) (B j) ℂ) (h : ∀ j, H j * F j = 1) :
    outside G i H * outside G i F = 1 := by
  classical
  exact kernel_left_inv _ _ (fun j => h j.val)

noncomputable def atNeighbour (j : G.neighborSet i) (M : Matrix (A j.val) (A j.val) ℂ) :
    Matrix (StarWords G A i) (StarWords G A i) ℂ := open Classical in
  combine 1 (kernel (onSite j (A := fun k : G.neighborSet i => A k.val) M))

omit [Fintype V] [Fintype (Exterior G i)] in
theorem atNeighbour_mulVec (j : G.neighborSet i) (M : Matrix (A j.val) (A j.val) ℂ)
    (f : StarWords G A i → ℂ) :
    (atNeighbour G i j M).mulVec f = actAt G A i j M f := by
  classical
  funext x
  rw [atNeighbour, combine_one_mulVec, kernel_onSite_mulVec]
  unfold actAt
  apply Finset.sum_congr rfl
  intro t _
  congr 2
  have eq (d e : DecidableEq (G.neighborSet i)) :
      @Function.update (G.neighborSet i) (fun k => A k.val) d x.2 j t =
      @Function.update (G.neighborSet i) (fun k => A k.val) e x.2 j t := by
    rw [Subsingleton.elim d e]
  exact congrArg (Prod.mk x.1) (eq _ _)

omit [Fintype V] [Fintype (Exterior G i)] in
theorem atNeighbour_intertwine (F : ∀ j, Matrix (B j) (A j) ℂ)
    (j : G.neighborSet i) (D : Matrix (A j.val) (A j.val) ℂ) (E : Matrix (B j.val) (B j.val) ℂ)
    (h : E * F j.val = F j.val * D) :
    atNeighbour G i j E * inside G i F = inside G i F * atNeighbour G i j D := by
  classical
  simp only [atNeighbour, inside, combine_mul, Matrix.one_mul, Matrix.mul_one, kernel_comp]
  congr 2
  funext k
  by_cases hk : k = j
  · subst k; simpa using h
  · simp [onSite_else hk]

/-- Local preservers of any two coefficient arrays related by an
invertible product of site matrices correspond under conjugation. -/
theorem preserves_global_change
    (F : ∀ j, Matrix (B j) (A j) ℂ) (H : ∀ j, Matrix (A j) (B j) ℂ)
    (h : ∀ j, H j * F j = 1) (h' : ∀ j, F j * H j = 1)
    (source : Words A → ℂ) (target : Words B → ℂ)
    (change_state : target = (kernel F).mulVec source)
    (j : G.neighborSet i) (E : Matrix (B j.val) (B j.val) ℂ) :
    CoordinateAction.Preserves (flatten G i target) (atNeighbour G i j E) ↔
      CoordinateAction.Preserves (flatten G i source)
        (atNeighbour G i j (H j.val * E * F j.val)) := by
  classical
  let D := H j.val * E * F j.val
  have hc : E * F j.val = F j.val * D := by
    dsimp [D]
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, h', Matrix.one_mul]
  rw [change_state, change_flatten G i]
  exact preservation_change _ _ _ _ _ (inverse_inside G i F H h) (inverse_outside G i F H h)
    _ _ (atNeighbour_intertwine G i F j D E hc)

variable [∀ j, AddCommGroup (A j)] [∀ j, AddCommGroup (B j)]

/-- The actual computational axes of the global pairing coefficients are
read by the preserving matrices in a closed-star flattening. -/
theorem intrinsic_global (S : System G A)
    (girth : 5 ≤ G.egirth) (degree : ∀ j, 2 ≤ G.degree j)
    (j : G.neighborSet i) (M : Matrix (A j.val) (A j.val) ℂ) :
    CoordinateAction.Preserves (flatten G i S.amplitude) (atNeighbour G i j M) ↔
      ∀ x y, x ≠ y → M x y = 0 := by
  classical
  have he : (flatten G i S.amplitude).mulVec =
      flatAction G A i S.phases (externalPhase G A S.phases S.phases_symm i) := by
    funext f x
    change (∑ z, S.amplitude (joinStar G A i x.1 x.2 z) * f z) = _
    simp only [System.amplitude, coefficient_at_star G A S.phases S.phases_symm i girth]
    unfold flatAction
    apply Finset.sum_congr (by ext z; simp)
    intro _ _
    rfl
  unfold CoordinateAction.Preserves CoordinateAction.slice
  simp only [he, atNeighbour_mulVec]
  exact intrinsic_neighbour G A i S.phases girth degree _
    (externalPhase_unit G A S.phases S.phases_symm i) j M

/-- Every arbitrary product change between two global graph amplitudes
conjugates the full computational diagonal at each vertex. -/
theorem diag_transport (S : System G A) (T : System G B)
    (girth : 5 ≤ G.egirth) (degree : ∀ j, 2 ≤ G.degree j)
    (F : ∀ j, Matrix (B j) (A j) ℂ) (H : ∀ j, Matrix (A j) (B j) ℂ)
    (h : ∀ j, H j * F j = 1) (h' : ∀ j, F j * H j = 1)
    (change_state : T.amplitude = (kernel F).mulVec S.amplitude)
    (j : G.neighborSet i) (E : Matrix (B j.val) (B j.val) ℂ)
    (diag : ∀ x y, x ≠ y → E x y = 0) :
    ∀ x y, x ≠ y → (H j.val * E * F j.val) x y = 0 := by
  have hp := (intrinsic_global G i T girth degree j E).mpr diag
  exact (intrinsic_global G i S girth degree j _).mp
    ((preserves_global_change G i F H h h' _ _ change_state j E).mp hp)

end CatalyticCodes.GraphCovariance

#print axioms CatalyticCodes.GraphCovariance.preserves_global_change
#print axioms CatalyticCodes.GraphCovariance.diag_transport
