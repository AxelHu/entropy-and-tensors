import SliceDescent.ZeroSums

/-! Full slice rank from weighted zero-sum support. -/
namespace SliceDescent.ZeroSums
open Finset Module
noncomputable section
variable {K L J : Type*} [Field K] [Field L] [Algebra K L]
  [Fintype J] [AddCommGroup J] [DecidableEq J] {n : ℕ}
  {w : J → L} {T : (Fin (n+2) → J) → K}

omit [AddCommGroup J] [DecidableEq J] in
lemma slices (T : (Fin (n+2) → J) → K) (x : Fin n → J → K) (y z : J → K) :
    form T (head z (head y x)) =
      ∑ u, T u * (z (u 0) * (y (u (Fin.succ 0)) * ∏ i, x i (u i.succ.succ))) := by
  unfold form
  apply sum_congr rfl
  intro u _
  rw [Fin.prod_univ_succ,Fin.prod_univ_succ]
  simp only [head,Fin.cons_zero,Fin.cons_succ]

def pair (T : (Fin (n+2) → J) → K) (x : Fin n → J → K) :
    (J → K) →ₗ[K] Dual K (J → K) where
  toFun y :=
    { toFun := fun z => form T (head z (head y x))
      map_add' := by intro u v; simp [slices,add_mul,mul_add,sum_add_distrib]
      map_smul' := by
        intro c z
        simp only [slices,Pi.smul_apply,smul_eq_mul,mul_sum,RingHom.id_apply]
        exact sum_congr rfl fun _ _ => by ring }
  map_add' := by
    intro y u; apply LinearMap.ext; intro z
    change form T (head z (head (y+u) x)) =
      form T (head z (head y x)) + form T (head z (head u x))
    simp [slices,add_mul,mul_add,sum_add_distrib]
  map_smul' := by
    intro c y; apply LinearMap.ext; intro z
    change form T (head z (head (c • y) x)) = c * form T (head z (head y x))
    simp only [slices,Pi.smul_apply,smul_eq_mul,mul_sum]
    exact sum_congr rfl fun _ _ => by ring

lemma regular (pt : Pattern w T) (fw : Free K w)
    {x : Fin n → J → K} (hx : ∀ i, x i ≠ 0) : Function.Injective (pair T x) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro y h
  obtain ⟨i,hi⟩ := recover pt fw (head y x) (fun z => LinearMap.congr_fun h z)
  cases i using Fin.cases with
  | zero => exact hi
  | succ i => exact False.elim (hx i (by simpa [head] using hi))

theorem full (pt : Pattern w T) (fw : Free K w) :
    sr K (form T) = Fintype.card J := by
  let a : Fin (n+2) := 0
  let b : Fin (n+2) := Fin.succ 0
  have dim : finrank K (J → K) = Fintype.card J := finrank_pi K
  apply le_antisymm
  · rw [← dim]
    apply one_slot a
    intro x hx
    apply sum_eq_zero
    intro u _
    rw [prod_eq_zero (mem_univ a) (by rw [hx]; rfl), mul_zero]
  obtain ⟨B,hB,hc⟩ := optimal K (form_zero T)
  rw [hc,bill]
  by_cases h : ∃ i, B i = ⊥
  · obtain ⟨i,hi⟩ := h
    apply (show Fintype.card J ≤ cod (B i) by rw [hi]; simp [cod,dim]).trans
    exact single_le_sum (f:= fun j => cod (B j)) (fun _ _ => Nat.zero_le _) (mem_univ i)
  push Not at h
  choose x hx hne using fun i : Fin n => (Submodule.ne_bot_iff _).mp (h i.succ.succ)
  have hm : (B b).map (pair T x) ≤ (B a).dualAnnihilator := by
    rintro _ ⟨y,hy,rfl⟩
    apply ((B a).mem_dualAnnihilator _).mpr
    intro z hz
    apply hB (head z (head y x))
    intro i
    cases i using Fin.cases with
    | zero => exact hz
    | succ j =>
      cases j using Fin.cases with
      | zero => simpa only [head,Fin.cons_succ,Fin.cons_zero] using hy
      | succ i => simpa only [head,Fin.cons_succ] using hx i
  have e := Submodule.finrank_mono hm
  rw [← (Submodule.equivMapOfInjective _ (regular pt fw hne) (B b)).finrank_eq] at e
  have eg := Subspace.finrank_add_finrank_dualAnnihilator_eq (B a)
  rw [Fin.sum_univ_succ,Fin.sum_univ_succ]
  change _ ≤ cod (B a) + (cod (B b) + _)
  unfold cod
  omega

end
end SliceDescent.ZeroSums
