import Mathlib.Data.Matrix.Mul
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.Algebra.BigOperators.Ring.Finset

/-! # Local basis changes on general coefficient arrays -/

open scoped BigOperators
namespace CatalyticCodes.CoordinateAction

variable {K : Type*} [Field K]
variable {I : Type*} [Fintype I] [DecidableEq I]
variable {A B C : I → Type*}
variable [∀ i, Fintype (A i)] [∀ i, Fintype (B i)] [∀ i, Fintype (C i)]

/-- The matrix of a product of sitewise maps, in elementary coordinates. -/
def kernel (F : ∀ i, Matrix (B i) (A i) K) : Matrix (∀ i, B i) (∀ i, A i) K :=
  fun b a => ∏ i, F i (b i) (a i)

omit [DecidableEq I] [∀ i, Fintype (A i)] [∀ i, Fintype (B i)] in
@[simp] theorem kernel_apply (F : ∀ i, Matrix (B i) (A i) K) (b : ∀ i, B i) (a : ∀ i, A i) :
    kernel F b a = ∏ i, F i (b i) (a i) := rfl

omit [∀ i, Fintype (A i)] [∀ i, Fintype (C i)] in
theorem kernel_comp (F : ∀ i, Matrix (C i) (B i) K) (H : ∀ i, Matrix (B i) (A i) K) :
    kernel F * kernel H = kernel (fun i => F i * H i) := by
  classical
  ext c a
  simp only [Matrix.mul_apply, kernel_apply, ← Finset.prod_mul_distrib, Fintype.prod_sum]

omit [DecidableEq I] [∀ i, Fintype (A i)] in
theorem kernel_id [∀ i, DecidableEq (A i)] [DecidableEq (∀ i, A i)] :
    kernel (fun i => (1 : Matrix (A i) (A i) K)) = 1 := by
  classical
  ext a b
  simp only [kernel_apply, Matrix.one_apply]
  by_cases h : a = b
  · subst b; simp
  · rw [if_neg h]
    obtain ⟨i, hi⟩ : ∃ i, a i ≠ b i := by
      by_contra! hh
      exact h (funext hh)
    exact Finset.prod_eq_zero (Finset.mem_univ i) (if_neg hi)

omit [∀ i, Fintype (A i)] in
/-- The product of the inverse local matrices is the inverse product
matrix, with no extra assumptions on the dimensions. -/
theorem kernel_left_inv [∀ i, DecidableEq (A i)] [DecidableEq (∀ i, A i)]
    (F : ∀ i, Matrix (B i) (A i) K) (H : ∀ i, Matrix (A i) (B i) K)
    (h : ∀ i, H i * F i = 1) : kernel H * kernel F = 1 := by
  rw [kernel_comp]
  simpa only [h] using kernel_id (K := K) (A := A)

variable {Q : Type*} [Fintype Q]

/-- Change the row and column coordinates of a flattening. The column
coefficient matrix is transposed, not adjointed: a slice contracts an
arbitrary linear functional. -/
theorem flatten_kernel {P P' Q' : Type*} [Fintype P] [Fintype P'] [Fintype Q']
    (S : Matrix P Q K) (L : Matrix P' P K) (R : Matrix Q' Q K) :
    (L * S * R.transpose) = Matrix.of (fun p q =>
      ∑ t : P × Q, (L p t.1 * R q t.2) * S t.1 t.2) := by
  classical
  ext p q
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply, Fintype.sum_prod_type,
    Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro _ _
  apply Finset.sum_congr rfl
  intro _ _
  ac_rfl


section Rectangular

variable {P P' Q Q' : Type*}
variable [Fintype P] [Fintype P'] [Fintype Q] [Fintype Q']

def slice (S : Matrix P Q K) : Set (P → K) := Set.range S.mulVec

def Preserves (S : Matrix P Q K) (D : Matrix P P K) : Prop :=
  ∀ f ∈ slice S, D.mulVec f ∈ slice S

omit [Fintype P'] in
theorem slice_change [DecidableEq Q] (S : Matrix P Q K)
    (L : Matrix P' P K) (R : Matrix Q' Q K) (R' : Matrix Q Q' K)
    (h' : R' * R = 1) :
    slice (L * S * R.transpose) = L.mulVec '' slice S := by
  ext f
  constructor
  · rintro ⟨g,rfl⟩
    exact ⟨S.mulVec (R.transpose.mulVec g), ⟨_,rfl⟩, by
      rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]⟩
  · rintro ⟨_,⟨g,rfl⟩,rfl⟩
    refine ⟨R'.transpose.mulVec g,?_⟩
    have hh : R.transpose * R'.transpose = 1 := by
      rw [← Matrix.transpose_mul]
      classical
      rw [h', Matrix.transpose_one]
    rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, Matrix.mul_assoc (L * S), hh, Matrix.mul_one]

theorem preservation_change [DecidableEq P] [DecidableEq Q] (S : Matrix P Q K)
    (L : Matrix P' P K) (L' : Matrix P P' K) (R : Matrix Q' Q K) (R' : Matrix Q Q' K)
    (hL : L' * L = 1) (hR : R' * R = 1)
    (D : Matrix P P K) (D' : Matrix P' P' K) (intertwine : D' * L = L * D) :
    Preserves (L * S * R.transpose) D' ↔ Preserves S D := by
  classical
  have change_slice := slice_change S L R R' hR
  have hv (f : P → K) : D'.mulVec (L.mulVec f) = L.mulVec (D.mulVec f) := by
    rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, intertwine]
  have inj : Function.Injective L.mulVec := by
    intro u v huv
    have hu (f : P → K) : L'.mulVec (L.mulVec f) = f := by
      rw [Matrix.mulVec_mulVec,hL,Matrix.one_mulVec]
    simpa only [hu] using congrArg L'.mulVec huv
  unfold Preserves
  rw [change_slice]
  constructor
  · intro h f hf
    obtain ⟨g,hg,hfg⟩ := h _ ⟨f,hf,rfl⟩
    rw [hv] at hfg
    rwa [inj hfg] at hg
  · rintro h f ⟨g,hg,rfl⟩
    exact ⟨_,h _ hg,(hv g).symm⟩

end Rectangular

section Binary

variable {m n p m' n' p' : Type*}

/-- Group two coefficient kernels. -/
def combine (M : Matrix m n K) (N : Matrix m' n' K) :
    Matrix (m × m') (n × n') K := fun i j => M i.1 j.1 * N i.2 j.2

@[simp] theorem combine_apply (M : Matrix m n K) (N : Matrix m' n' K) (i : m × m') (j : n × n') :
    combine M N i j = M i.1 j.1 * N i.2 j.2 := rfl

theorem combine_mul [Fintype n] [Fintype n'] (M : Matrix m n K) (N : Matrix m' n' K)
    (P : Matrix n p K) (Q : Matrix n' p' K) :
    combine M N * combine P Q = combine (M * P) (N * Q) := by
  classical
  ext i j
  simp only [Matrix.mul_apply, combine_apply, Fintype.sum_prod_type, Finset.sum_mul, Finset.mul_sum]
  conv_rhs => rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro _ _
  apply Finset.sum_congr rfl
  intro _ _
  ac_rfl

theorem combine_one [DecidableEq n] [DecidableEq n'] :
    combine (1 : Matrix n n K) (1 : Matrix n' n' K) = 1 := by
  ext a b
  simp only [combine_apply, Matrix.one_apply, Prod.ext_iff]
  by_cases h : a.1 = b.1 <;> by_cases h' : a.2 = b.2 <;> simp [h,h']

end Binary


section SingleSite

variable [∀ i, DecidableEq (A i)]

def onSite (j : I) (M : Matrix (A j) (A j) K) (k : I) : Matrix (A k) (A k) K :=
  if h : k = j then h.symm ▸ M else 1

omit [Fintype I] [∀ i, Fintype (A i)] in
@[simp] theorem onSite_here (j : I) (M : Matrix (A j) (A j) K) :
    onSite j M j = M := by simp [onSite]

omit [Fintype I] [∀ i, Fintype (A i)] in
theorem onSite_else {j k : I} (h : k ≠ j) (M : Matrix (A j) (A j) K) :
    onSite j M k = 1 := dif_neg h

theorem kernel_onSite_mulVec (j : I) (M : Matrix (A j) (A j) K)
    (f : (∀ i, A i) → K) (x : ∀ i, A i) :
    (kernel (onSite j M)).mulVec f x = ∑ a : A j, M (x j) a * f (Function.update x j a) := by
  classical
  have evaluate (a : A j) :
      kernel (onSite j M) x (Function.update x j a) = M (x j) a := by
    unfold kernel
    rw [Finset.prod_eq_single j]
    · simp
    · intro k _ hk
      rw [onSite_else hk, Function.update_of_ne hk]
      simp
    · simp
  symm
  change _ = ∑ u : (∀ i, A i), kernel (onSite j M) x u * f u
  refine Finset.sum_bij_ne_zero (fun a _ _ => Function.update x j a) (by simp) ?_ ?_ ?_
  · intro a _ _ b _ _ he
    simpa using congrFun he j
  · intro u _ hu
    have he (k : I) (hk : k ≠ j) : u k = x k := by
      by_contra ne
      have hz : kernel (onSite j M) x u = 0 := by
        apply Finset.prod_eq_zero (Finset.mem_univ k)
        simp [onSite_else hk, Ne.symm ne]
      exact hu (by rw [hz,zero_mul])
    have hp : Function.update x j (u j) = u := by
      funext k
      by_cases hk : k = j
      · subst k; simp
      · rw [Function.update_of_ne hk, he k hk]
    refine ⟨u j,Finset.mem_univ _,?_,hp⟩
    rwa [← hp,evaluate] at hu
  · intro a _ _
    rw [evaluate]

end SingleSite

theorem combine_one_mulVec {m n p : Type*} [Fintype m] [DecidableEq m] [Fintype n]
    (N : Matrix p n K) (f : m × n → K) (x : m × p) :
    (combine (1 : Matrix m m K) N).mulVec f x = N.mulVec (fun q => f (x.1,q)) x.2 := by
  change (∑ y : m × n, combine (1 : Matrix m m K) N x y * f y) = _
  rw [Fintype.sum_prod_type, Finset.sum_eq_single x.1]
  · change (∑ q : n, _ * f (x.1,q)) = ∑ q : n, _
    simp
  · intro y _ h
    simp [Ne.symm h]
  · simp

end CatalyticCodes.CoordinateAction
