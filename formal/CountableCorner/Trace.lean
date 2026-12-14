import CountableCorner.Separation

/-! A test using only scalar values of bilinear maps to the presented module. -/
namespace CountableCorner
open LayerCriterion PiTensorProduct Submodule
noncomputable section
variable {R I A : Type*} [CommRing R] [AddCommGroup A] [Module R A]
variable {K : Type*} [CommRing K] [Algebra R K]
variable (p : (I →₀ R) →ₗ[R] A) (f g : A →ₗ[R] K)

abbrev Grid := Bi R (I →₀ R)
    ((PiTensorProduct R (fun _ : Bool => I →₀ R)) ⧸ (corner (fun _ : Bool => p)).ker)

def Block (x : Bool → I →₀ R) (J : Submodule R K) : Prop :=
  ∀ U : Bi R (I →₀ R) A, Both p U → ∀ i,
    f (U x) * g (p (Finsupp.single i 1)) ∈ J

lemma read_zero {b : Bool} {x : Bool → I →₀ R} (h : p (x b) = 0) :
    read p b ((corner (fun _ : Bool => p)).ker.mkQ (tprod R x)) = 0 := by
  rw [read_val]
  ext i
  simp [col_apply,h]

lemma eligible (L M : Grid p) (b : Bool) (hL : L ∈ Slot _ (fun _ => p) b)
    (hM : M ∈ Slot _ (fun _ => p) (if b then false else true))
    (e : ∀ x, L x + M x = (corner (fun _ => p)).ker.mkQ (tprod R x))
    (i : I) :
    Both p (((Finsupp.lapply i).comp (read p b)).compMultilinearMap M) := by
  intro x j hj
  simp only [LinearMap.compMultilinearMap_apply,LinearMap.comp_apply]
  by_cases w : j = b
  · subst j
    have a := read_zero p hj
    rw [← e,hL x hj,zero_add] at a
    rw [a,map_zero]
  · have z : j = if b then false else true := by cases b <;> cases j <;> simp_all
    subst j
    rw [hM x hj,map_zero,map_zero]

variable {x : Bool → I →₀ R} {J : Submodule R K}

lemma fold_mem (h : Block p f g x J) (M : Grid p) (b : Bool)
    (hb : ∀ i : I, Both p (((Finsupp.lapply i).comp (read p b)).compMultilinearMap M)) :
    fold p f g (read p b (M x)) ∈ J := by
  rw [fold,Finsupp.lsum_apply,Finsupp.sum]
  apply Submodule.sum_mem
  intro i _
  exact h _ (hb i) i

theorem necessary (h : SplitImage (fun _ : Bool => p))
    (a : Block p f g x J) (c : Block p g f x J) :
    f (p (x false)) * g (p (x true)) ∈ J := by
  obtain ⟨L,M,hL,hM,e⟩ := split p h
  have w := J.add_mem
    (fold_mem p g f c L true (eligible p M L true hM hL (by simpa [add_comm] using e)))
    (fold_mem p f g a M false (eligible p L M false hL hM e))
  change ((fold p g f).comp (read p true)) (L x) + ((fold p f g).comp (read p false)) (M x) ∈ J at w
  rw [← compare,← map_add,e,LinearMap.comp_apply,read_val,fold_col] at w
  exact w

end
end CountableCorner
