import BlockDescent.Union

/-! Compression of a finite list of expanding pencils by one rectangular array. -/
namespace BlockDescent
open Submodule Function Finset
noncomputable section


variable {ι H : Type*} [Finite ι] [AddCommGroup H] [Finite H]
    {A C : ι → Type*} [∀ i, AddCommGroup (A i)] [∀ i, Finite (A i)]
    [∀ i, AddCommGroup (C i)] {n k c p q : ℕ}

theorem sieve (hp : 0 < p) (hq : 0 < q) (hk : n * q ≤ k * p)
    (hc : Nat.card (Σ i, Submodule ℤ (A i)) < 2 ^ c)
    (e : ∀ i, (Fin n → A i) → (Fin n → H) →ₗ[ℤ] C i)
    (growth : ∀ i x, Nat.card (span ℤ (Set.range x)) ^ p ≤ Nat.card (e i x).range ^ q) :
    ∃ w : Fin (k+c) → Fin n → H, ∀ i x, (∀ j, e i x (w j) = 0) → ∀ u, x u = 0 := by
  classical
  let J := Σ i, Submodule ℤ (A i)
  let X (s : J) := Fin n → s.2
  let Ω := Fin (k+c) → Fin n → H
  let P (s : J) (x : X s) (w : Ω) : Prop :=
    s.2 ≠ ⊥ ∧ span ℤ (Set.range (fun u => (x u).val)) = s.2 ∧
    ∀ j, e s.1 (fun u => (x u).val) (w j) = 0
  have scarce (s : J) (x : X s) :
      Nat.card {w // P s x w} * 2 ^ c * Nat.card (X s) ≤ Nat.card Ω := by
    by_cases hv : s.2 ≠ ⊥ ∧ span ℤ (Set.range (fun u => (x u).val)) = s.2
    · letI := Fintype.ofFinite s.2
      haveI : Nontrivial s.2 := Submodule.nontrivial_iff_ne_bot.mpr hv.1
      have m : 1 < Nat.card s.2 := by
        rw [Nat.card_eq_fintype_card]
        exact Fintype.one_lt_card_iff_nontrivial.mpr inferInstance
      have g := growth s.1 (fun u => (x u).val)
      rw [hv.2] at g
      have f : ∀ w, P s x w ↔ ∀ j, e s.1 (fun u => (x u).val) (w j) = 0 :=
        fun _ => ⟨fun z => z.2.2,fun z => ⟨hv.1,hv.2,z⟩⟩
      rw [show P s x = _ from funext (fun w => propext (f w))]
      unfold X
      rw [Nat.card_fun,Nat.card_fin]
      exact count_kernel _ (account hp hq m g hk)
    · haveI : IsEmpty {w // P s x w} := ⟨fun w => hv ⟨w.property.1,w.property.2.1⟩⟩
      simp
  obtain ⟨w,hw⟩ := avoid X P hc scarce
  refine ⟨w,fun i x h u => ?_⟩
  by_contra hn
  let L := span ℤ (Set.range x)
  have mem (v : Fin n) : x v ∈ L := Submodule.subset_span (Set.mem_range_self v)
  have ne : L ≠ ⊥ := L.ne_bot_iff.mpr ⟨x u,mem u,hn⟩
  exact hw ⟨i,L⟩ (fun v => ⟨x v,mem v⟩) ⟨ne,rfl,h⟩

end
end BlockDescent
