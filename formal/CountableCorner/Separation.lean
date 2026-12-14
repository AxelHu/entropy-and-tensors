import LayerCriterion.ImageClassification
import Mathlib.LinearAlgebra.Finsupp.LinearCombination

/-! A necessary condition for splitting a repeated quotient. For a scalar
pairing, some component of the identity must come from a finite row or
column of bilinear maps descending in both variables. -/
namespace CountableCorner
open LayerCriterion PiTensorProduct Submodule
noncomputable section
variable {R I A : Type*} [CommRing R] [AddCommGroup A] [Module R A]

abbrev Bi (R X A : Type*) [CommRing R] [AddCommGroup X] [Module R X]
    [AddCommGroup A] [Module R A] := MultilinearMap R (fun _ : Bool => X) A

def PT {X : Type*} (u v : X) (i : Bool) : X := if i then v else u

variable {X : Type*} [AddCommGroup X] [Module R X]

def Both (p : X →ₗ[R] A) (T : Bi R X A) : Prop :=
  ∀ (x : Bool → X) i, p (x i) = 0 → T x = 0

lemma split (p : X →ₗ[R] A) (h : SplitImage (fun _ : Bool => p)) :
    ∃ L M : Bi R X ((PiTensorProduct R (fun _ : Bool => X)) ⧸ (corner (fun _ : Bool => p)).ker),
    L ∈ Slot _ (fun _ => p) false ∧ M ∈ Slot _ (fun _ => p) true ∧
    ∀ x, L x + M x = (corner (fun _ => p)).ker.mkQ (tprod R x) := by
  let f := fun _ : Bool => p
  let T := (corner f).ker.mkQ.compMultilinearMap (tprod R)
  have a : T ∈ Slices _ f := by
    apply slices_if_image f h
    have d : lift T = (corner f).ker.mkQ := by
      apply PiTensorProduct.ext
      apply MultilinearMap.ext
      intro x
      rw [LinearMap.compMultilinearMap_apply,lift.tprod]
    rw [d,Submodule.ker_mkQ]
  rw [Slices,iSup_bool_eq,Submodule.mem_sup] at a
  obtain ⟨M,hm,L,hl,e⟩ := a
  exact ⟨L,M,hl,hm,fun x => by rw [add_comm,← MultilinearMap.add_apply,e]; rfl⟩

variable {K : Type*} [CommRing K] [Algebra R K]
variable (p : (I →₀ R) →ₗ[R] A) (f g : A →ₗ[R] K)

def col (x : A) (y : I →₀ R) : I →₀ A :=
  Finsupp.linearCombination R (fun i => Finsupp.single i x) y

lemma col_apply (x : A) (y : I →₀ R) (i : I) : col x y i = y i • x := by
  classical
  induction y using Finsupp.induction_linear with
  | zero => simp [col]
  | add y z a b => simp [col] at a b ⊢; rw [a,b, add_smul]
  | single j r =>
    by_cases e : j = i <;> simp [col,e]

def row (b : Bool) : Bi R (I →₀ R) (I →₀ A) where
  toFun x := col (p (x b)) (x (if b then false else true))
  map_update_add' := by
    intro d x i u v
    ext k
    cases b <;> cases i <;> simp [col_apply,add_smul,smul_add]
  map_update_smul' := by
    intro d x i a u
    ext k
    cases b <;> cases i <;> simp [col_apply,mul_smul] <;> rw [smul_comm]

lemma row_kernel (b : Bool) :
    (corner (fun _ : Bool => p)).ker ≤ (lift (row p b)).ker := by
  have l : row p b ∈ Slot _ (fun _ => p) b := by
    intro x hx
    ext i
    simp [row,col_apply, show p (x b) = 0 from hx]
  exact fun _ h => ((slot_kernel _ b).mp l) ((corner_kernel _).mp h b)

def read (b : Bool) : ((PiTensorProduct R (fun _ : Bool => I →₀ R)) ⧸
    (corner (fun _ : Bool => p)).ker) →ₗ[R] (I →₀ A) :=
  (corner (fun _ : Bool => p)).ker.liftQ (lift (row p b)) (row_kernel p b)

lemma read_val (b : Bool) (x : Bool → I →₀ R) :
    read p b ((corner (fun _ : Bool => p)).ker.mkQ (tprod R x)) =
      col (p (x b)) (x (if b then false else true)) := by
  change lift (row p b) (tprod R x) = _
  rw [lift.tprod]
  rfl

def fold : (I →₀ A) →ₗ[R] K :=
  Finsupp.lsum R fun i => (LinearMap.mulRight R (g (p (Finsupp.single i 1)))).comp f

lemma fold_col (x : A) (y : I →₀ R) :
    fold p f g (col x y) = f x * g (p y) := by
  induction y using Finsupp.induction_linear with
  | zero => simp [col]
  | add y z a b => simp only [col,map_add,mul_add] at a b ⊢;rw [a,b]
  | single i r =>
    have hr : (Finsupp.single i r : I →₀ R) = r • Finsupp.single i 1 := by simp
    rw [col,Finsupp.linearCombination_single,map_smul,fold,Finsupp.lsum_single,hr,
      map_smul,map_smul]
    simp

lemma compare : (fold p f g).comp (read p false) = (fold p g f).comp (read p true) := by
  apply LinearMap.ext
  intro x
  obtain ⟨y,rfl⟩ := (corner (fun _ : Bool => p)).ker.mkQ_surjective x
  let m := (corner (fun _ : Bool => p)).ker.mkQ
  refine DFunLike.congr_fun (show ((fold p f g).comp (read p false)).comp m =
    ((fold p g f).comp (read p true)).comp m from ?_) y
  apply PiTensorProduct.ext
  ext x
  simp only [m,LinearMap.compMultilinearMap_apply,LinearMap.comp_apply,read_val,fold_col]
  exact mul_comm _ _

end
end CountableCorner
