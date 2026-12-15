import ExteriorSieve.RowBound
import ExteriorSieve.Contract

noncomputable section
namespace ExteriorSieve
open Finset Function Module
open scoped Classical

variable {K V W : Type} [Field K] [AddCommGroup V] [Module K V]
  [AddCommGroup W] [Module K W] {h : ℕ}

variable {ι : Type} [Fintype ι]

def block (F : ι → Bil K W) : Bil K (ι → W) where
  toFun x :=
    { toFun := fun y => ∑ i, F i (x i) (y i)
      map_add' := by intros; simp [sum_add_distrib]
      map_smul' := by intros; simp [mul_sum] }
  map_add' := by intros; ext; simp [sum_add_distrib]
  map_smul' := by intros; ext; simp [mul_sum]

lemma block_apply (F : ι → Bil K W) (x y : ι → W) :
    block F x y = ∑ i, F i (x i) (y i) := rfl

def weight (F : ι → Bil K W) := ∑ i, finrank K (F i).range

lemma block_rank [FiniteDimensional K W] (F : ι → Bil K W) :
    finrank K (block F).range = weight F := by
  let R : (ι → W) →ₗ[K] (∀ i, (F i).range) := LinearMap.pi
    (fun i => (F i).rangeRestrict.comp (LinearMap.proj i))
  have sr : R.range = ⊤ := by
    apply LinearMap.range_eq_top.mpr
    intro y
    choose x hx using fun i => (y i).property
    exact ⟨x,funext fun i => Subtype.ext (hx i)⟩
  have eq : R.ker = (block F).ker := by
    ext x
    rw [LinearMap.mem_ker,LinearMap.mem_ker]
    constructor
    · intro hx
      have hz (i : ι) : F i (x i) = 0 :=
        congrArg (fun z : (F i).range => z.val) (congrFun hx i)
      ext v
      simp [block_apply,hz]
    · intro hx
      ext i v
      have e := DFunLike.congr_fun hx (Pi.single i v)
      rw [block_apply,sum_eq_single i] at e
      · simpa using e
      · intro j _ hj
        simp [hj]
      · simp
  have a := LinearMap.finrank_range_add_finrank_ker (K := K) (V := ι → W)
    (V₂ := ∀ i, (F i).range) R
  haveI : ∀ i, Module.Free K (F i).range := fun i => Module.Free.of_divisionRing K ↥(F i).range
  haveI : ∀ i, Module.Finite K (F i).range := fun i => inferInstance
  rw [eq,sr,finrank_top,finrank_pi_fintype] at a
  exact Nat.add_right_cancel ((block F).finrank_range_add_finrank_ker.trans a.symm)

def duo (f : Alt K W 2) : Bil K W where
  toFun x :=
    { toFun := fun y => ((f.curryLeft x).curryLeft y) (0 : Fin 0 → W)
      map_add' := by
        intro y z
        rw [map_add, AlternatingMap.add_apply]
      map_smul' := by
        intro c y
        change ((f.curryLeft x).curryLeft (c • y)) (0 : Fin 0 → W) = _
        rw [map_smul, AlternatingMap.smul_apply]
        rfl }
  map_add' := by intros; ext; simp
  map_smul' := by intros; ext; simp

omit [Fintype ι] in
lemma duo_rank [FiniteDimensional K W] {f : Alt K W 2} (hn : f ≠ 0) :
    2 ≤ finrank K (duo f).range := by
  rw [←cod_ker]
  apply height (f := f) _ hn
  apply in_strip.mpr
  intro x hx
  have z := LinearMap.mem_ker.mp hx
  apply AlternatingMap.ext
  intro a
  have e' : Matrix.vecCons (a 0) (0 : Fin 0 → W) = a := by
    funext j;rw [show j = 0 by exact Subsingleton.elim _ _];rfl
  rw [←e']
  exact DFunLike.congr_fun z (a 0)

lemma duo_weight [FiniteDimensional K W] (f : ι → Alt K W 2) :
    2 * (supp f).card ≤ weight (fun i => duo (f i)) := by
  unfold weight supp
  rw [card_filter,mul_sum]
  apply sum_le_sum
  intro i _
  split
  · simpa using duo_rank (K := K) (W := W) (f := f i) (by assumption)
  · simp

lemma Rel.isotropic {f : ι → Alt K W 2} {P : V →ₗ[K] (ι → W)} (r : Rel P f) (x y : V) :
    block (fun i => duo (f i)) (P x) (P y) = 0 := by
  have z := r.eval (Matrix.vecCons x (fun _ => y))
  rw [block_apply]
  convert z using 1
  apply sum_congr rfl
  intro i _
  change f i (Matrix.vecCons (P x i) (Matrix.vecCons (P y i) (0 : Fin 0 → W))) = _
  congr 1
  funext j
  cases j using Fin.cases
  · rfl
  case succ j =>
    rw [show j = 0 by exact Subsingleton.elim _ _];rfl

end ExteriorSieve
end
