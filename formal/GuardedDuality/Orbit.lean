import GuardedDuality.Bins
import GuardedDuality.Reduction
import Mathlib.GroupTheory.Perm.DomMulAct

/-! # A finite symmetric-group realization of all the histograms -/
namespace GuardedDuality.Witness
open Channel
noncomputable section

abbrev RowIndex := Σ i : Fin 8, Fin (32 * (row i).2)
abbrev Sym := Equiv.Perm RowIndex

def colour (S : Finset Point) (x : RowIndex) := S ∩ (row x.1).1

def stabilizer (S : Finset Point) : Subgroup Sym where
  carrier := {g | colour S ∘ g = colour S}
  one_mem' := rfl
  mul_mem' := by
    intro g f h k
    change colour S ∘ g = colour S at h
    exact (congrArg (fun z => z ∘ f) h).trans k
  inv_mem' := by
    intro g h
    change colour S ∘ g = colour S at h
    ext1 x
    exact (congrFun h (g.symm x) |>.symm).trans (congrArg _ (g.apply_symm_apply x))

lemma compatible (S : Finset Point) (g : Sym) :
    g ∈ stabilizer S ↔ ∀ i ∈ S, g ∈ stabilizer {i} := by
  have view (T) : g ∈ stabilizer T ↔
      ∀ x : RowIndex, ∀ i ∈ T, (i ∈ (row (g x).1).1 ↔ i ∈ (row x.1).1) := by
    change colour T ∘ g = colour T ↔ _
    simp only [funext_iff,Function.comp_apply,colour,Finset.ext_iff,Finset.mem_inter]
    aesop
  simp only [view,Finset.mem_singleton]
  exact ⟨fun h i t x j e => e.symm ▸ h x i t,fun h x i t => h i t x i rfl⟩

lemma count_rows : Fintype.card RowIndex = 32 * 12 := by
  rw [Fintype.card_sigma]
  simp only [Fintype.card_fin,← Finset.mul_sum,weight]

lemma count_fiber (S C : Finset Point) :
    Fintype.card {x // colour S x = C} = 32 * bin S C := by
  rw [Fintype.card_subtype,Finset.card_filter,Fintype.sum_sigma,bin,Finset.mul_sum]
  refine Finset.sum_congr rfl ?_
  intro i _
  by_cases h : S ∩ (row i).1 = C <;> simp [colour,h]

lemma trim (L : Multiset ℕ) :
    ((L.filter (· ≠ 0)).map F).prod = (L.map F).prod := by
  induction L using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    by_cases h : a = 0
    · subst a; simp [ih,show F 0 = 1 by decide +kernel]
    · simp [h,ih]

lemma count_stabilizer (S : Finset Point) :
    Nat.card (stabilizer S) = ((fibers S).map F).prod := by
  have r : Nat.card (stabilizer S) =
      Fintype.card {g : Sym // colour S ∘ g = colour S} := by
    rw [← Nat.card_eq_fintype_card]
    rfl
  rw [r,DomMulAct.stabilizer_card]
  simp only [count_fiber]
  have u := trim ((Finset.univ : Finset (Finset Point)).val.map (bin S))
  rw [show ((Finset.univ : Finset (Finset Point)).val.map (bin S)).filter (· ≠ 0) =
       ↑(fibers S) from bins_check S,Multiset.map_coe,Multiset.prod_coe,Multiset.map_map] at u
  exact u.symm

lemma balance (S : Finset Point) :
    (stabilizer S).index * ((fibers S).map F).prod = F 12 := by
  rw [← count_stabilizer,Subgroup.index_mul_card,Nat.card_eq_fintype_card,
    Fintype.card_perm,count_rows,F]

def process : Source (Fin 20000 → Sym) where
  face S := Subgroup.pi Set.univ (fun _ => stabilizer S)
  criterion S x := by
    simp only [Subgroup.mem_pi,Set.mem_univ,forall_true_left]
    constructor
    · exact fun h i hi j => (compatible _ _).mp (h j) i hi
    · exact fun h j => (compatible _ _).mpr (fun i hi => h i hi j)

lemma copies (S) : (process.face S).index = (stabilizer S).index ^ 20000 := by
  unfold process
  simp only [Subgroup.index_pi,Finset.prod_const,Finset.card_univ,Fintype.card_fin]

end
end GuardedDuality.Witness
