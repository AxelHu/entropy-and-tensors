import ChannelFlags.Rigidity

/-! An asymmetric peak for two intersected flags, including flat steps. -/
open Finset
namespace ChannelFlags
set_option maxHeartbeats 1200000

open Module
variable {K U V W : Type*} [Field K]
  [AddCommGroup U] [Module K U] [AddCommGroup V] [Module K V]
  [AddCommGroup W] [Module K W]
variable {I : Type*} {D : I → Type*} [∀ i, DivisionRing (D i)] [∀ i, Algebra K (D i)]
  {B : U →ₗ[K] V →ₗ[K] W}
variable {X : Flag K U} {Y : Flag K V} {a b : ℕ}

theorem Flag.spread (X : Flag K U) {j n : ℕ} (e : j ≤ n) : X.w n + j ≤ X.w j + n := by
  induction n, e using Nat.le_induction with
  | base => rfl
  | succ n _ ih =>
    have h : X.w (n+1) ≤ X.w n + 1 := X.step n
    omega

theorem skinny (C : Atlas B D) (X : Flag K U) (Y : Flag K V)
    (x : X.w 1 ≤ 1) (y : Y.w 1 ≤ 1) (n : ℕ) (hn : 0 < n) (hx : 0 < X.w n) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ n ∧ Y.w n ≤ cost B (X.atN k) (Y.atN k) ∧
      2*k + X.w n + Y.w n ≤ cost B (X.atN k) (Y.atN k) + 2 + 2*n := by
  classical
  let T k := cost B (X.atN k) (Y.atN k)
  let S := (Icc 1 n).filter (fun k => X.w k + Y.w k ≤ T k + 2)
  have ne : S.Nonempty := ⟨1,mem_filter.mpr ⟨mem_Icc.mpr ⟨le_rfl,hn⟩,by omega⟩⟩
  let j := S.max' ne
  obtain ⟨hj,hj'⟩ := mem_filter.mp (show j ∈ S from S.max'_mem ne)
  obtain ⟨lo,hi⟩ := mem_Icc.mp hj
  have hc : Cheap B X Y j n := by
    intro k h l
    by_contra! hbad
    exact h.not_ge (S.le_max' k (mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega,l⟩,hbad⟩))
  refine ⟨j,lo,hi,hc.interval C hi hx,?_⟩
  have := X.spread hi
  have := Y.spread hi
  unfold T at hj'
  omega

theorem estimate {r t n x y k d : ℝ} (hr : 0 ≤ r) (hl : r ≤ 2) (hx : x ≤ n)
    (hd : y ≤ d) (hk : 2*k+x+y ≤ d+2+2*n) (he : d ≤ r*k+t) :
    (1-r/2)*n-r-t ≤ (n-x)+(n-y) := by
  nlinarith only [mul_le_mul_of_nonneg_left hk hr,he,
    mul_le_mul_of_nonneg_left hd (sub_nonneg.mpr hl),
    mul_le_mul_of_nonneg_left hx (sub_nonneg.mpr hl)]
end ChannelFlags
