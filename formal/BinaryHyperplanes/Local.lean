import BinaryHyperplanes.Normal

/-! The intrinsic, one-sided radical hypothesis and restrictions of a division tensor. -/
open Finset
namespace BinaryHyperplanes
set_option maxHeartbeats 1200000

open Module Function
variable {V W : Type*} [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]
  [FiniteDimensional K V] [FiniteDimensional K W]
variable {B : V →ₗ[K] V →ₗ[K] W} {ι : Type*} [Fintype ι] [DecidableEq ι]

def Regular (B : V →ₗ[K] V →ₗ[K] W) : Prop :=
  ∀ x, x ≠ 0 → Injective (B x)

def Thin (B : V →ₗ[K] V →ₗ[K] W) : Prop :=
  ∀ c : Dual K W, c ≠ 0 → ∀ x y, x ≠ 0 → y ≠ 0 →
    (∀ t, c (B x t) = 0) → (∀ t, c (B y t) = 0) → x = y

def restrict (B : V →ₗ[K] V →ₗ[K] W) (H : Submodule K V) : H →ₗ[K] H →ₗ[K] W :=
  (B.comp H.subtype).compl₂ H.subtype

omit [FiniteDimensional K V] [FiniteDimensional K W] in
theorem restricted_regular (h : Regular B) (H : Submodule K V) : Regular (restrict B H) := by
  intro x nx
  exact (h x (fun u => nx (Subtype.ext u))).comp H.subtype_injective

theorem detect (h : Regular B) (same : finrank K V = finrank K W)
    (c : Dual K W) (nz : c ≠ 0) (x : V) (nx : x ≠ 0) : c.comp (B x) ≠ 0 := by
  intro g
  have surj : Surjective (B x) :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank same).mp (h x nx)
  apply nz
  ext e
  obtain ⟨t,rfl⟩ := surj e
  exact LinearMap.congr_fun g t

theorem restricted_thin (h : Regular B) (same : finrank K V = finrank K W)
    (H : Submodule K V) (cod : finrank K H + 1 = finrank K V) : Thin (restrict B H) := by
  obtain ⟨z,_,_,uniq⟩ := normal H cod
  intro c nz x y nx ny hx hy
  have f (a : H) (na : a ≠ 0) (ha : ∀ t, c (restrict B H a t) = 0) :
      c.comp (B a) = z :=
    (uniq (c.comp (B a)) (fun t ht => ha ⟨t,ht⟩)).resolve_left
      (detect h same c nz a (fun e => na (Subtype.ext e)))
  have g := (f _ nx hx).trans (f _ ny hy).symm
  apply Subtype.ext
  by_contra ne
  apply detect h same c nz (x-y) (sub_ne_zero.mpr ne)
  ext t
  have ht : c (B x t) = c (B y t) := LinearMap.congr_fun g t
  simp [ht]

omit [FiniteDimensional K V] [FiniteDimensional K W] in
theorem twiceV (v : W) : v + v = 0 := by
  have g : ((1:K)+1) • v = 0 := by rw [twice,zero_smul]
  simpa only [add_smul,one_smul] using g

def diagonal (B : V →ₗ[K] V →ₗ[K] W) (s : ∀ x y, B x y = B y x) : V →ₗ[K] W where
  toFun x := B x x
  map_add' x y := by
    simp only [map_add,LinearMap.add_apply]
    rw [s y x,add_assoc,← add_assoc (B x y),twiceV,zero_add]
  map_smul' r x := by
    rcases bit r with h|h <;> simp [h]

omit [FiniteDimensional K V] [FiniteDimensional K W] in
theorem diag_inj (s : ∀ x y, B x y = B y x) (h : Regular B) : Injective (diagonal B s) := by
  refine (injective_iff_map_eq_zero _).mpr (fun x hx => ?_)
  by_contra nx
  exact nx (h x nx (hx.trans (map_zero (B x)).symm))

noncomputable def table (B : V →ₗ[K] V →ₗ[K] W) (b : Basis ι K V) (i j : ι) : W := B (b i) (b j)
end BinaryHyperplanes
