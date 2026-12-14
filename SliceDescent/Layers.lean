import SliceDescent.Box

/-! Leading-coordinate flags in an arbitrary split filtration.
The dimension count does not require nestedness. -/
namespace SliceDescent
open Finset Module
noncomputable section
variable {K : Type*} [Field K]
  {V : Type*} [AddCommGroup V] [Module K V]
  {A : Type*} [AddCommGroup A] [Module K A]

lemma nullity (U : Submodule K V) [FiniteDimensional K V] (f : V →ₗ[K] A) :
    finrank K (U.map f) + finrank K (U ⊓ LinearMap.ker f : Submodule K V) =
      finrank K U := by
  have h := (f.domRestrict U).finrank_range_add_finrank_ker
  rw [LinearMap.range_domRestrict,LinearMap.ker_domRestrict] at h
  rw [← U.map_comap_subtype,
      ← (Submodule.equivMapOfInjective U.subtype U.subtype_injective _).finrank_eq]
  exact h

def window (c : ℕ → V →ₗ[K] A) (U : Submodule K V) (j : ℕ) : Submodule K V where
  carrier := {x | x ∈ U ∧ ∀ k, j ≤ k → c k x = 0}
  add_mem' hx hy := ⟨U.add_mem hx.1 hy.1,fun k hk => by
    rw [map_add,hx.2 _ hk,hy.2 _ hk,add_zero]⟩
  zero_mem' := ⟨U.zero_mem,fun k _ => map_zero _⟩
  smul_mem' r _ hx := ⟨U.smul_mem r hx.1,fun k hk => by
    rw [map_smul,hx.2 _ hk,smul_zero]⟩

def layer (c : ℕ → V →ₗ[K] A) (U : Submodule K V) (j : ℕ) : Submodule K A :=
  (window c U (j+1)).map (c j)

lemma on_layer {j : ℕ} {c : ℕ → V →ₗ[K] A} {U : Submodule K V} {v : A} :
    v ∈ layer c U j ↔ ∃ x ∈ U, (∀ k, j < k → c k x = 0) ∧ c j x = v := by
  exact ⟨fun ⟨x,h,e⟩ => ⟨x,h.1,h.2,e⟩, fun ⟨x,h,h',e⟩ => ⟨x,⟨h,h'⟩,e⟩⟩

variable {c : ℕ → V →ₗ[K] A} {n : ℕ} [FiniteDimensional K V]

theorem layer_sum (hc : ∀ x, (∀ j, c j x = 0) → x = 0)
    (ht : ∀ k, n ≤ k → ∀ x, c k x = 0) (U : Submodule K V) :
    ∑ j ∈ range n, finrank K (layer c U j) = finrank K U := by
  have e : window c U 0 = ⊥ := by
    refine bot_unique fun x hx => (Submodule.mem_bot _).mpr ?_
    exact hc _ fun j => hx.2 _ (Nat.zero_le j)
  have endp : window c U n = U :=
    le_antisymm (fun _ hx => hx.1) (fun x hx => ⟨hx,fun k hk => ht k hk x⟩)
  have loop (j : ℕ) : ∑ k ∈ range j, finrank K (layer c U k) = finrank K (window c U j) := by
    induction j with
    | zero => rw [e]; simp
    | succ j ih =>
      have eq : window c U (j+1) ⊓ LinearMap.ker (c j) = window c U j := by
        apply le_antisymm
        · intro x hx
          refine ⟨hx.1.1,fun k hk => ?_⟩
          rcases eq_or_lt_of_le hk with rfl | h
          · exact hx.2
          · exact hx.1.2 _ h
        · intro x hx
          exact ⟨⟨hx.1,fun k hk => hx.2 k (by omega)⟩, hx.2 j le_rfl⟩
      rw [sum_range_succ,ih,add_comm,← eq]
      exact nullity _ _
  exact (loop n).trans (by rw [endp])

theorem cod_sum [FiniteDimensional K A]
    (hc : ∀ x, (∀ j, c j x = 0) → x = 0)
    (ht : ∀ k, n ≤ k → ∀ x, c k x = 0)
    (hd : finrank K V = n * finrank K A) (U : Submodule K V) :
    ∑ j ∈ range n, cod (layer c U j) = cod U := by
  have h := sum_congr (s₁ := range n) rfl (fun j _ => cod_eq (layer c U j))
  rw [sum_add_distrib,layer_sum hc ht,sum_const,card_range,smul_eq_mul,← hd,← cod_eq U] at h
  exact Nat.add_right_cancel h

end
end SliceDescent
