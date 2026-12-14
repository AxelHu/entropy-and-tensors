import TwinFiltration.Shift

/-! All intermediate representatives may be chosen independently. -/
namespace TwinFiltration.Tensor
open LayerPacking Submodule
open Function
noncomputable section
variable {ι : Type*} [Fintype ι] {X : ι → Type*} [∀ i, AddCommGroup (X i)]
  {W : Type*} [AddCommGroup W] {p m l d t u e n : ℕ}
  {T : MultilinearMap ℤ X W} {U : ∀ i, Submodule ℤ (X i)} {x y : ∀ i, X i}

open SlidingPencil MixedSubstitution

lemma compare (hz : Vanishes T U) (hk : Fintype.card ι ≤ 2*u)
    (hm : 2^n = m) (ht : 16*(u*m) ≤ t)
    (tx : ∀ i, Series p u m t n (U i) (x i))
    (s : ℕ) (hs : s ≤ n) (h : ∀ i, Wide p u m t (2^s) (U i) (x i) (y i)) :
    p^t • T x = p^(height (Fintype.card ι) t (2^s)) • T y := by
  classical
  induction s generalizing y with
  | zero =>
    have he : ∀ i, p^t • x i = p^t • y i := fun i => by simpa [offset] using (h i).agree
    simpa only [height,offset,pow_zero,tsub_self,mul_zero,zero_mul,tsub_zero] using plain T _ he
  | succ s ih =>
    have le := Nat.le_of_succ_le hs
    choose z hz' using fun i => (tx i).levels s le
    refine (ih le hz').trans ?_
    have he := (Nat.pow_le_pow_right (by decide : 0 < 2) hs).trans hm.le
    rw [pow_succ'] at h he ⊢
    exact step hz hk he ht hz' h

theorem zero (hz : Vanishes T U) (hu : 0 < u) (hk : Fintype.card ι ≤ 2*u)
    (hm : 2^n = m) (ht : 16*(u*m) ≤ t) (tu : t ≤ 32*(u*m))
    (tx : ∀ i, Series p u m t n (U i) (x i)) : p^t • T x = 0 := by
  choose y hy using fun i => (tx i).levels n le_rfl
  rw [compare hz hk hm ht tx n le_rfl hy,hm]
  rw [hm] at hy
  choose b hb he using fun i => (tx i).ceiling
  let z := fun i => p^(offset m) • b i
  have hz' (i) : z i ∈ depth p m (U i) := (depth p m (U i)).nsmul_mem (hb i) _
  let l := height (Fintype.card ι) t m
  have h₀ := amount hk m
  have h₁ : 3*(u*m) ≤ l := by unfold l height;omega
  have g (i) : y i ∈ domain p u m l (32*(u*m)) (U i) :=
    inside (hy i) (by unfold l height;omega) le_rfl
  have h (i) : p^(l+32*(u*m)) • y i = p^(l+32*(u*m)) • z i := by
    apply boost (t:=32*(u*m)) _ (by omega)
    unfold z
    rw [←boost (hy i).agree tu,smul_comm (p^(32*(u*m))),he,smul_comm]
  rw [descend hz hk g (fun i => inside_small hu h₁ (hz' i)) h]
  exact on_short hz hz' (show m * Fintype.card ι ≤ l by nlinarith)

#print axioms zero

end
end TwinFiltration.Tensor
