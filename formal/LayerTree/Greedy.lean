import LayerTree.Policy

/-! Each slot pays for common boundaries only while it remains active. -/
namespace LayerTree
open LayerPacking Submodule Function TwinFiltration.Tensor LayerCriterion
noncomputable section
universe w j v
variable {ι : Type j} [Fintype ι] {X : ι → Type v} [∀ i, AddCommGroup (X i)]
  [∀ i, Finite (X i)] {W : Type w} [AddCommGroup W] {p d e t m n : ℕ}
  {T : MultilinearMap ℤ X W} {U K : ∀ i, Submodule ℤ (X i)}
  {x y : ∀ i, X i} {S : Finset ι} {i : ι}

open Finset

def tri (n : ℕ) : ℝ := (n:ℝ)*(n-1)/2

lemma tri_next (n : ℕ) : tri (n+1) = tri n + n := by
  unfold tri;push_cast;ring

lemma tri_inc (n s : ℕ) : tri n ≤ tri (n+s) := by
  induction s with
  | zero => exact le_rfl
  | succ s ih =>
    rw [←add_assoc,tri_next]
    exact ih.trans (le_add_of_nonneg_right (Nat.cast_nonneg _))

omit [Fintype ι] in
theorem greedy (hp : p.Prime) (hX : ∀ i, Primary p (X i)) {a : ι → ℕ → ℕ}
    (profile : ∀ i d, Peaks p (release p d (U i)) {a i d})
    (budget : ∀ i d, (a i d:ℝ)*dropP p (U i) ≤ cod p (U i))
    (bound : ∀ i ∈ S, (d:ℝ)*dropP p (U i) ≤ n*cod p (U i)) :
    ∃ K : ∀ i, Submodule ℤ (X i), (∀ i, K i ≤ U i) ∧ (∀ i ∉ S, K i = U i) ∧
      (∀ i ∈ S, cod p (K i) - cod p (U i) ≤ (tri (n+S.card)-tri n)*cod p (U i)) ∧
      Policy.{w} p U K S d := by
  classical
  induction S using Finset.strongInductionOn generalizing d n with
  | _ S ih =>
    rcases S.eq_empty_or_nonempty with empty|ne
    · subst S
      refine ⟨U,fun _ => le_rfl,fun _ _ => rfl,by simp,by simp,?_⟩
      intro W _ T x t dt ready _
      have h := ready.finish (by simp)
      obtain ⟨l,hl⟩ := Nat.exists_eq_add_of_le' dt
      rw [hl,pow_add,mul_smul,h,smul_zero]
    obtain ⟨i,hi,hmin⟩ := exists_min_image S (fun j => a j d) ne
    let R := S.erase i
    have ir : i ∉ R := notMem_erase _ _
    have eq : insert i R = S := insert_erase hi
    have sub : R ⊆ S := erase_subset _ _
    have b (j) (hj : j ∈ R) :
        ((d+a i d:ℕ):ℝ)*dropP p (U j) ≤ ((n+1:ℕ):ℝ)*cod p (U j) := by
      have z : (a i d:ℝ) ≤ a j d := by exact_mod_cast hmin j (sub hj)
      push_cast
      linarith [mul_le_mul_of_nonneg_right z (drop_nonneg (p:=p) (U j)),
        budget j d,bound j (sub hj)]
    obtain ⟨J,ju,jo,c,r⟩ := ih R (erase_ssubset hi) b
    choose I iu cut cost using fun j => inspect hp (U j) d
    let K := fun j => if j ∈ S then I j ⊓ J j else U j
    have k (j) (hj : j ∈ S) : K j = I j ⊓ J j := if_pos hj
    refine ⟨K,?_,fun j hj => if_neg hj,?_,?_⟩
    · intro j
      by_cases hj : j ∈ S
      · rw [k j hj];exact inf_le_right.trans (ju _)
      simp [K,hj]
    · intro j hj
      have e : n+S.card = n+1+R.card := by
        have l := congrArg Finset.card eq
        rw [card_insert_of_notMem ir] at l
        omega
      have z : cod p (J j) - cod p (U j) ≤ (tri (n+1+R.card)-tri (n+1))*cod p (U j) := by
        by_cases hr : j ∈ R
        · exact c j hr
        rw [jo j hr,sub_self]
        exact mul_nonneg (sub_nonneg.mpr (tri_inc _ _)) (cod_nonneg _)
      rw [k _ hj,e]
      rw [tri_next] at z
      linarith [cost j, bound j hj,cod_mod (p:=p) (iu j) (ju j)]
    rw [←eq]
    refine Policy.pivot (a:=fun j => a j d) hp hX ir (fun j _ => profile j d)
      (fun j hj => hmin j (sub hj)) ?_ ?_ r
    · intro j hj
      rw [eq] at hj
      rw [k j hj]
      exact (depth_mono inf_le_left _).trans (cut j)
    intro j hj
    rw [k j (sub hj)];exact inf_le_right

end
end LayerTree
