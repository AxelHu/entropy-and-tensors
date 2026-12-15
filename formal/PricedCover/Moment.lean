import PricedCover.Collision

/-! The variance is exactly the density of coincident nonzero contractions. -/
namespace PricedCover
open Finset Function LocalDecoder
noncomputable section
variable {p m : ℕ} {I V : Type}

open scoped Classical
variable {X Y : Type} [Fintype Y] [DecidableEq Y] [Zero Y]

lemma sum_squares (A : Finset X) (f : X → Y) :
    (∑ x ∈ A, (fibre A f (f x)).card) = collisions A f + (fibre A f 0).card^2 := by
  rw [←sum_fiberwise A f (fun x => (fibre A f (f x)).card)]
  have key (y : Y) : ∑ x ∈ A.filter (fun x => f x = y), (fibre A f (f x)).card =
      (fibre A f y).card^2 := by
    rw [sum_congr rfl (fun x hx => congrArg (fun b => (fibre A f b).card)
      (mem_filter.mp hx).2),sum_const,nsmul_eq_mul,Nat.cast_id,sq]
    rfl
  simp_rw [key]
  exact (sum_erase_add _ _ (mem_univ 0)).symm

variable [NeZero p] [Fintype I] [DecidableEq I] [Fintype V] [DecidableEq V]
  (c : (I → V) → ℕ)

lemma multiply_bias (i : I) (z : Tags p m I V) :
    ((quiet i (fixed c z)).card:ℂ)^2 =
      ∑ x, ∑ y, ZMod.stdAddChar (tensor c y z - tensor c x z) := by
  let ψ := ZMod.stdAddChar (N:=p^m)
  let f := fun y => ψ (tensor c y z)
  have pos : (∑ y, f y) = ((quiet i (fixed c z)).card:ℂ) := bias_count i _ (fixed_multi _ _)
  have neg : (∑ x, ψ (-(tensor c x z))) = ((quiet i (fixed c z)).card:ℂ) := by
    have h := congrArg (starRingEnd ℂ) pos
    rw [map_sum,Complex.conj_natCast] at h
    simp only [AddChar.map_neg_eq_conj]
    exact h
  rw [sq,←congrArg₂ (· * ·) neg pos,sum_mul_sum]
  apply sum_congr rfl
  intro x _
  apply sum_congr rfl
  intro y _
  rw [sub_eq_add_neg,AddChar.map_add_eq_mul,mul_comm]

lemma second_moment (i : I) :
    ∑ z : Tags p m I V, (quiet i (fixed c z)).card^2 =
      (collisions univ (tensor (p:=p) (m:=m) c) + (silence p m c).card^2) *
        Fintype.card (Tags p m I V) := by
  let F := tensor (p:=p) (m:=m) c
  let Z := Fintype.card (Tags p m I V)
  have orth (x y : Data p m I V) :
      (∑ z, ZMod.stdAddChar (F y z - F x z)) = if F y = F x then (Z:ℂ) else 0 := by
    have h (z w) : F y (z+w) - F x (z+w) = (F y z - F x z) + (F y w - F x w) := by
      unfold F
      rw [(tensor_multi _).tag,(tensor_multi _).tag];ring
    have eq : (∀ z, F y z - F x z = 0) ↔ F y = F x :=
      ⟨fun h => funext fun z => sub_eq_zero.mp (h z),fun e z => by rw [e,sub_self]⟩
    rw [character_sum _ h];simp only [eq,Z]
  have part (x : Data p m I V) :
      (∑ z, ∑ y, ZMod.stdAddChar (F y z - F x z)) =
        ((fibre univ F (F x)).card:ℂ) * Z := by
    rw [sum_comm]
    simp_rw [orth]
    rw [←sum_filter,sum_const,nsmul_eq_mul]
    rfl
  have s : fibre univ F 0 = silence p m c := by
    ext x
    simp only [fibre,silence,mem_filter,mem_univ,true_and]
    exact ⟨fun e => fun z => congrFun e z,fun e => funext e⟩
  have e : ∑ z : Tags p m I V, ((quiet i (fixed c z)).card:ℂ)^2 =
      (((collisions univ F + (silence p m c).card^2:ℕ):ℂ)) * Z := by
    simp_rw [multiply_bias]
    rw [sum_comm]
    change (∑ x, ∑ z, ∑ y, ZMod.stdAddChar (F y z - F x z)) = _
    simp_rw [part]
    rw [←sum_mul,←Nat.cast_sum,sum_squares,s]
  exact_mod_cast e

end
end PricedCover
