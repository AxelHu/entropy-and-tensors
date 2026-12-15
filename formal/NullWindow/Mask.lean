import FactorialThreshold.Pressure

noncomputable section
namespace NullWindow
open Finset Function Module ExteriorSieve FactorialThreshold
open scoped Classical

variable {K V W : Type} [Field K] [AddCommGroup V] [Module K V]
  [AddCommGroup W] [Module K W] {k h r a d n : ℕ}

variable {ι : Type} [DecidableEq ι] {s : Finset ι}

lemma unused_cancel (g : Finset ι → K) {i : ι} (hi : i ∈ s)
    (hg : ∀ z : Finset ι, g (insert i z) = g z) :
    ∑ z ∈ s.powerset, (-1 : K)^z.card * g z = 0 := by
  rw [←insert_erase hi,sum_powerset_insert (notMem_erase _ _),←sum_add_distrib]
  apply sum_eq_zero
  intro z hz
  have hn : i ∉ z := fun h => notMem_erase i s (mem_powerset.mp hz h)
  rw [card_insert_of_notMem hn,hg,pow_succ]
  ring

/-- A mixed finite difference of order > k of the k-th exterior action is zero. -/
lemma mask_sum (hs : k < s.card) (P : ι → V →ₗ[K] V) (f : Alt K V k) :
    ∑ z ∈ s.powerset, ((-1 : K)^z.card) •
      pull (LinearMap.id - ∑ i ∈ z, P i : V →ₗ[K] V) k f = 0 := by
  obtain ⟨a,ha⟩ := card_pos.mp (Nat.zero_le k |>.trans_lt hs)
  refine AlternatingMap.ext fun v => ?_
  let X (z : Finset ι) (j : Fin k) (i : ι) :=
    (if a=i then v j else 0) - if i ∈ z then P i (v j) else 0
  have hv (z : Finset ι) (hz : z ∈ s.powerset) (j : Fin k) :
      (LinearMap.id - ∑ i ∈ z, P i : V →ₗ[K] V) (v j) = ∑ i ∈ s, X z j i := by
    unfold X
    rw [sum_sub_distrib,sum_ite_eq,if_pos ha,←sum_filter,LinearMap.sub_apply,
      LinearMap.id_apply,LinearMap.sum_apply]
    congr 1
    exact (sum_congr (filter_mem_eq_inter .. |>.trans (inter_eq_right.mpr
      (mem_powerset.mp hz))) fun _ _ => rfl).symm
  let ev : Alt K V k →ₗ[K] K := {
    toFun := fun f => f v
    map_add' := by intros; rfl
    map_smul' := by intros; rfl }
  change ev (∑ z ∈ s.powerset, ((-1 : K)^z.card) •
      pull (LinearMap.id - ∑ i ∈ z, P i : V →ₗ[K] V) k f) = ev 0
  rw [map_sum,map_zero]
  simp only [map_smul,smul_eq_mul]
  have hx (z : Finset ι) (hz : z ∈ s.powerset) :
      (-1 : K)^z.card * (pull (LinearMap.id - ∑ i ∈ z, P i : V →ₗ[K] V) k f) v =
      ∑ r ∈ Fintype.piFinset (fun _ : Fin k => s),
        (-1 : K)^z.card * f (fun j => X z j (r j)) := by
    rw [← mul_sum]
    change _ * f ((LinearMap.id - ∑ i ∈ z, P i : V →ₗ[K] V) ∘ v) = _
    rw [show ((LinearMap.id - ∑ i ∈ z, P i : V →ₗ[K] V) ∘ v) = (fun j => ∑ i ∈ s, X z j i)
      from funext (hv z hz)]
    exact congrArg (fun b : K => (-1 : K)^z.card * b) (f.toMultilinearMap.map_sum_finset (α := fun _ => ι) (X z) (fun _ => s))
  change ∑ z ∈ s.powerset, (-1 : K)^z.card * (pull (LinearMap.id - ∑ i ∈ z, P i : V →ₗ[K] V) k f) v = 0
  rw [sum_congr rfl hx, sum_comm]
  apply sum_eq_zero
  intro r _
  have hn : ¬s ⊆ univ.image r := by
    intro h
    have hc := (card_le_card h).trans card_image_le
    simp only [card_univ,Fintype.card_fin] at hc
    omega
  obtain ⟨i,hi,hri⟩ := not_subset.mp hn
  apply unused_cancel _ hi
  intro z
  congr 1
  funext j
  have hr : r j ≠ i := fun h => hri (mem_image.mpr ⟨j,mem_univ _,h⟩)
  simp [X,hr]

end NullWindow
end
