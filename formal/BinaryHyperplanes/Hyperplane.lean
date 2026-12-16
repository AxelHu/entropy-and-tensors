import BinaryHyperplanes.Bounds

/-! For any binary symmetric division tensor every hyperplane covers every output. -/
open Finset
namespace BinaryHyperplanes
set_option maxHeartbeats 1200000

open Module Function

theorem hyperplane_bounds {V W : Type*}
    [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    [AddCommGroup W] [Module K W] [FiniteDimensional K W]
    (B : V →ₗ[K] V →ₗ[K] W) (same : finrank K V = finrank K W)
    (big : 4 ≤ finrank K V) (s : ∀ x y, B x y = B y x)
    (nz : ∀ x y, B x y = 0 → x = 0 ∨ y = 0)
    (U : Submodule K V) (cod : finrank K U + 1 = finrank K V)
    (e : W) (ne : e ≠ 0) :
    let m := Nat.card {p : U × U // B p.1 p.2 = e}
    finrank K V ≤ 2 * m + 2 ∧ finrank K V + 1 + 2 * m ≤ 2^finrank K V := by
  have h : Regular B := by
    intro x hx
    exact (injective_iff_map_eq_zero _).mpr (fun y e => (nz x y e).resolve_left hx)
  rw [same]
  exact intrinsic_bounds (B := restrict B U) (fun x y => s x y)
    (restricted_regular h U) (restricted_thin h same U cod) (big.trans_eq same)
    (cod.trans same) ne

theorem cover {V W : Type*}
    [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    [AddCommGroup W] [Module K W] [FiniteDimensional K W]
    (B : V →ₗ[K] V →ₗ[K] W) (same : finrank K V = finrank K W)
    (big : 4 ≤ finrank K V) (s : ∀ x y, B x y = B y x)
    (nz : ∀ x y, B x y = 0 → x = 0 ∨ y = 0)
    (U : Submodule K V) (cod : finrank K U + 1 = finrank K V) (e : W) :
    ∃ x ∈ U, ∃ y ∈ U, B x y = e := by
  by_cases ze : e = 0
  · exact ⟨0,U.zero_mem,0,U.zero_mem,by simp [ze]⟩
  have h := (hyperplane_bounds B same big s nz U cod e ze).1
  have u : 0 < Nat.card {p : U × U // B p.1 p.2 = e} := by omega
  obtain ⟨⟨⟨x,y⟩,p⟩⟩ := (Nat.card_pos_iff.mp u).1
  exact ⟨x,x.property,y,y.property,p⟩

theorem obstruction {V W : Type*}
    [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    [AddCommGroup W] [Module K W] [FiniteDimensional K W]
    (B : V →ₗ[K] V →ₗ[K] W) (same : finrank K V = finrank K W)
    (big : 4 ≤ finrank K V) (s : ∀ x y, B x y = B y x)
    (nz : ∀ x y, B x y = 0 → x = 0 ∨ y = 0)
    (U : Submodule K V) (cod : finrank K U + 1 = finrank K V)
    {T : Type*} [AddCommGroup T] [Module K T]
    (p : W →ₗ[K] T) (drop : ¬Injective p) :
    ∃ x ∈ U, ∃ y ∈ U, x ≠ 0 ∧ y ≠ 0 ∧ p (B x y) = 0 := by
  rw [injective_iff_map_eq_zero] at drop
  push Not at drop
  obtain ⟨e,zero,ne⟩ := drop
  obtain ⟨x,hx,y,hy,q⟩ := cover B same big s nz U cod e
  exact ⟨x,hx,y,hy,fun ex => ne (by rw [← q,ex];simp),fun ey => ne (by rw [← q,ey];simp),
    by rw [q,zero]⟩
end BinaryHyperplanes
