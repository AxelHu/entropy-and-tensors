import PricedCover.FiniteGap
import Mathlib.LinearAlgebra.Multilinear.Basic

/-! The pivot witnesses form a basis. Express an arbitrary map in
these coordinates without a structure theorem for finite groups. -/
namespace PricedCover
open Finset Function LocalDecoder
noncomputable section
variable {p m : ℕ} {I V : Type}

abbrev Axis (p m : ℕ) (V : Type) := V → Cyc p m

variable [Fintype V] [NeZero p]

def frame (B : V → Axis p m V) : Axis p m V →ₗ[ℤ] Axis p m V where
  toFun y := ∑ v, y v • B v
  map_add' x y := by simp only [Pi.add_apply,add_smul,sum_add_distrib]
  map_smul' c x := by
    simp only [Pi.smul_apply,smul_sum]
    apply sum_congr rfl
    intro v _
    rw [smul_assoc];rfl

lemma basis_exists (hp : p.Prime) (K : Obs p m V) :
    ∃ B : V → Axis p m V, Bijective (frame B) ∧
      ∀ v, p^(price K hp v) • B v ∈ K := by
  choose x hx u l using hasRow K hp
  let B := fun v => reduce p m (x v)
  refine ⟨B,?_,hx⟩
  have e : (frame B : Axis p m V → Axis p m V) = act (fun v w => x w v) := by
    funext y v
    change (∑ w, y w • B w) v = _
    simp only [sum_apply,Pi.smul_apply,smul_eq_mul,B,reduce_eq,act]
    exact sum_congr rfl fun _ _ => mul_comm _ _
  rw [e]
  suffices hi : Injective (act (p:=p) (m:=m) (fun v w => x w v)) from
    ⟨hi,Finite.injective_iff_surjective.mp hi⟩
  apply triangular (f:=fun v => Fintype.card V - level v)
  · intro v
    have prime : Prime (p:ℤ) := by simpa [Int.prime_iff_natAbs_prime] using hp
    exact prime.coprime_iff_not_dvd.mpr (by simpa [dv] using u v)
  intro v w ne le
  have lt : level v < level w := by
    have n : level w ≠ level v := mt (@level_inj V _ _ _) ne
    have b : level v < Fintype.card V := (Fintype.equivFin V v).isLt
    omega
  simpa [dv] using l w v lt

variable [Fintype I] [DecidableEq I]
    {T : Data p m I V → Cyc p m}

omit [Fintype V] [Fintype I] [NeZero p] in
def multilinear (h : DataMulti T) :
    MultilinearMap ℤ (fun _ : I => Axis p m V) (Cyc p m) :=
  MultilinearMap.mk' T h fun x i c y =>
    map_zsmul (AddMonoidHom.mk' (fun z => T (update x i z)) (fun u v => h x i u v)) c y

lemma expand_basis (h : DataMulti T) (B : I → V → Axis p m V) (x : Data p m I V) :
    T (fun i => frame (B i) (x i)) =
      ∑ e : I → V, (∏ i, x i (e i)) * T (fun i => B i (e i)) := by
  let g := fun i v => ((x i v).val : ℤ) • B i v
  have u (i : I) : frame (B i) (x i) = ∑ v, g i v := by
    change (∑ v, x i v • B i v) = _
    apply sum_congr rfl
    intro v _
    funext w
    change x i v * B i v w = ((x i v).val:ℤ) • (B i v w)
    rw [zsmul_eq_mul,Int.cast_natCast,ZMod.natCast_zmod_val]
  simp_rw [u]
  let L := multilinear h
  change L (fun i => ∑ v, g i v) = _
  rw [L.map_sum (α:=fun _ => V) g]
  apply sum_congr rfl
  intro e _
  have q := L.map_smul_univ (fun i => ((x i (e i)).val:ℤ)) (fun i => B i (e i))
  rw [zsmul_eq_mul,Int.cast_prod] at q
  simp only [Int.cast_natCast,ZMod.natCast_zmod_val] at q
  exact q

end
end PricedCover
