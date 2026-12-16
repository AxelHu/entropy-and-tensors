import BinaryHyperplanes.Intrinsic

/-! At least dimension-many nonzero rows are needed for the alternating Gram form. -/
open Finset
namespace BinaryHyperplanes
set_option maxHeartbeats 1200000

open Module Function
variable {V W : Type*} [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]
  [FiniteDimensional K V] [FiniteDimensional K W]
variable {B : V →ₗ[K] V →ₗ[K] W} {ι : Type*} [Fintype ι] [DecidableEq ι]

omit [FiniteDimensional K V] [FiniteDimensional K W] in
theorem supplement (low : Thin B) (z : Dual K W) (nz : z ≠ 0) :
    ∃ l : Dual K V, ∀ x, (∀ y, z (B x y) = 0) → l x = 0 → x = 0 := by
  by_cases h : ∃ x, x ≠ 0 ∧ ∀ y, z (B x y) = 0
  · obtain ⟨x,nx,hx⟩ := h
    have ex : Dual.eval K V x ≠ 0 :=
      (map_ne_zero_iff _ (Module.eval_apply_injective K)).mpr nx
    obtain ⟨l,hl⟩ := hit _ ex
    change l x = 1 at hl
    refine ⟨l,fun y hy ly => ?_⟩
    by_contra ny
    rw [low z nz y x ny nx hy hx,hl] at ly
    exact one_ne_zero ly
  exact ⟨0,fun x u _ => not_ne_iff.mp (fun n => h ⟨x,n,u⟩)⟩

omit [FiniteDimensional K V] [FiniteDimensional K W] in
theorem dimension_cap [Fintype V] (s : ∀ x y, B x y = B y x) (low : Thin B)
    (big : 2 ≤ finrank K V) (z : Dual K W) (nz : z ≠ 0) (diag : ∀ x, z (B x x) = 0)
    (S : Finset (Dual K W))
    (g : ∀ x y, (∑ c ∈ S, c (B x x) * c (B y y)) = z (B x y)) :
    finrank K V ≤ #S := by
  classical
  obtain ⟨l,h⟩ := supplement low z nz
  have one (x : V) : (∑ c ∈ S, c (B x x)) = 0 := by
    have w := g x x
    simp_rw [selfmul] at w
    exact w.trans (diag x)
  have cap (T : Finset (Dual K W))
      (cover : ∀ x, (∀ c ∈ T, c (B x x) = 0) → ∀ c ∈ S, c (B x x) = 0) :
      finrank K V ≤ #T + 1 := by
    let A : V → (T → K) × K := fun x => (fun c => c.val (diagonal B s x), l x)
    have inj : Injective A := by
      intro x y e
      have ne (c : Dual K W) (hc : c ∈ T) : c (B (x-y) (x-y)) = 0 := by
        change c (diagonal B s (x-y)) = 0
        rw [map_sub,map_sub,sub_eq_zero]
        exact congrFun (congrArg Prod.fst e) ⟨c,hc⟩
      apply sub_eq_zero.mp
      refine h _ (fun j => ?_) ?_
      · rw [← g]
        exact sum_eq_zero (fun c hc => by rw [cover _ ne c hc,zero_mul])
      rw [map_sub,sub_eq_zero]
      exact congrArg Prod.snd e
    have p := Fintype.card_le_of_injective A inj
    rw [Module.card_eq_pow_finrank (K:=K),Fintype.card_prod,Fintype.card_fun,
      Fintype.card_coe,ZMod.card,← pow_succ] at p
    exact (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp p
  by_cases ns : S.Nonempty
  · obtain ⟨a,ha⟩ := ns
    rw [← card_erase_add_one ha]
    apply cap
    intro x hx c hc
    by_cases eq : c = a
    · subst c
      have u := one x
      rw [← add_sum_erase _ _ ha,sum_eq_zero hx,add_zero] at u
      exact u
    exact hx c (mem_erase.mpr ⟨eq,hc⟩)
  have e : S = ∅ := not_nonempty_iff_eq_empty.mp ns
  have p := cap S (fun _ hx => hx)
  rw [e,card_empty] at p
  omega
end BinaryHyperplanes
