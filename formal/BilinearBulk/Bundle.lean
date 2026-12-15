import BilinearBulk.Cut

noncomputable section
namespace BilinearBulk
open Finset Function Module
open scoped Classical

variable {K V X : Type} [Field K] [AddCommGroup V] [Module K V]
  [AddCommGroup X] [Module K X] {ι : Type} {n s m l v r q j N b c d : ℕ}

open BilinearExplosion BilinearTails BilinearMoments

variable [Fintype ι]

lemma all_tied {f g : ι → ℕ} (h : ∀ i, f i ≤ g i)
    (hw : ∑ i, g i ≤ ∑ i, f i) (i : ι) : f i = g i :=
  (sum_eq_sum_iff_of_le (s:=univ) (fun i _ => h i)).mp
    (le_antisymm (sum_le_sum (fun i _ => h i)) hw) i (mem_univ _)

lemma bounded_peak (f : X → ℕ) (h : ∀ x, f x ≤ n) :
    ∃ x, ∀ y, f y ≤ f x := by
  have a : Set.range f ⊆ Set.Iic n := by rintro _ ⟨x,rfl⟩;apply h
  obtain ⟨_,⟨x,rfl⟩,g⟩ := ((Set.finite_Iic _).subset a).exists_maximal
    (Set.range_nonempty f)
  exact ⟨x,fun y => (le_total (f y) (f x)).elim id (g ⟨_,rfl⟩)⟩

variable [FiniteDimensional K X]

omit [FiniteDimensional K X] in
lemma zero_check {W : Type} [AddCommGroup W] [Module K W]
    (g : X →ₗ[K] W) (h : ∀ x, g x = 0 → x = 0) : Injective g := by
  intro x y he
  exact sub_eq_zero.mp (h _ (by rw [map_sub,he,sub_self]))

lemma bundle {W : ι → Type} [∀ i, AddCommGroup (W i)] [∀ i, Module K (W i)]
    [∀ i, FiniteDimensional K (W i)] (f : ∀ i, X →ₗ[K] W i)
    (h : ∀ i, finrank K (W i) ≤ n) :
    finrank K X ≤ Fintype.card ι * n + finrank K (LinearMap.ker (LinearMap.pi f)) := by
  have a := (LinearMap.pi f).finrank_range_add_finrank_ker
  have b := (LinearMap.range (LinearMap.pi f)).finrank_le
  rw [finrank_pi_fintype] at b
  have c := sum_le_card_nsmul univ (fun i => finrank K (W i)) n (fun i _ => h i)
  rw [smul_eq_mul,card_univ] at c
  omega


end BilinearBulk
end
