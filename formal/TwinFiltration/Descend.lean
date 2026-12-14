import TwinFiltration.Protect

/-! Inside these input groups, the scaled form depends only
on a common deeper multiple of each coordinate. -/
namespace TwinFiltration.Tensor
open LayerPacking Submodule
open Function
noncomputable section
variable {ι : Type*} [Fintype ι] {X : ι → Type*} [∀ i, AddCommGroup (X i)]
  {W : Type*} [AddCommGroup W] {p m l d t u e n : ℕ}
  {T : MultilinearMap ℤ X W} {U : ∀ i, Submodule ℤ (X i)} {x y : ∀ i, X i}

open SlidingPencil MixedSubstitution

def domain (p u m l d : ℕ) {A : Type*} [AddCommGroup A] (B : Submodule ℤ A) :=
  high p m d B ⊓ depth p l (B.map (scale p (2*(u*m))))

lemma descend (hz : Vanishes T U) (hu : Fintype.card ι ≤ 2*u)
    (hx : ∀ j, x j ∈ domain p u m l d (U j)) (hy : ∀ j, y j ∈ domain p u m l d (U j))
    (he : ∀ j, p^(l+d) • x j = p^(l+d) • y j) : p^l • T x = p^l • T y := by
  classical
  refine unchanged (P:=fun j a => a ∈ domain p u m l d (U j) ∧ p^(l+d) • a = p^(l+d) • y j)
    (f:=fun z => p^l • T z) (fun j => ⟨hx j,he j⟩) (fun j => ⟨hy j,rfl⟩) ?_
  intro z hz' i a ha
  have m₀ := (domain p u m l d (U i)).sub_mem (hz' i).1 ha.1
  have g : p^l • T (update z i (z i - a)) = 0 := by
    refine high_vanish (m:=m) (d:=d) hz hu i ?_ ?_ ?_
    · rw [update_self];exact m₀.2
    · intro j h;rw [update_of_ne h];exact (hz' j).1.1
    · rw [update_self,smul_sub,(hz' i).2,ha.2,sub_self]
  rwa [T.map_update_sub,update_eq_self,smul_sub,sub_eq_zero] at g

variable {A : Type*} [AddCommGroup A] {B : Submodule ℤ A} {a b b' : A}

lemma inside (h : Wide p u m t e B a b) (hl : t-12*(u*e) ≤ l) (hd : d ≤ 32*(u*e)) :
    b ∈ domain p u m l d B := by
  refine ⟨?_,depth_incr _ hl h.low⟩
  have r : deep p (32*(u*e)) A ≤ deep p d A := by
    rintro _ ⟨v,rfl⟩
    refine ⟨p^(32*(u*e)-d) • v,?_⟩
    change p^d • (p^(32*(u*e)-d) • v) = p^(32*(u*e)) • v
    rw [←mul_smul,←pow_add,Nat.add_sub_of_le hd]
  exact (sup_le_sup_left r _) h.hi

lemma inside_small (hu : 0 < u) (hl : 3*(u*m) ≤ l) :
    depth p m B ≤ domain p u m l d B :=
  le_inf le_sup_left ((depth_incr (p:=p) B (Nat.le_mul_of_pos_left m hu)).trans
    ((safe B (u*m)).trans (depth_incr _ hl)))

lemma boost (h : p^t • a = p^t • b) (ht : t ≤ l) :
    p^l • a = p^l • b := by
  obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le' ht
  rw [pow_add,mul_smul,mul_smul,h]

end
end TwinFiltration.Tensor
