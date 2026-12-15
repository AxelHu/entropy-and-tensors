import AffineEmbeddings.Positive

/-! A rational cone contains the leading direction of every unbounded positive arithmetic ray. -/

noncomputable section
namespace AffineEmbeddings
open Finset
open scoped Classical
namespace RationalCone
variable {A : Type*} {I : Finset A} {β : A → ℝ} {a b x : ℝ} {y z : A → ℚ}

lemma scale (β : A → ℝ) (I : Finset A) (w : A → ℚ) (c : ℚ) :
    value β I (fun i => c*w i) = (c:ℝ)*value β I w := by
  simp only [value,Rat.cast_mul,mul_assoc,mul_sum]

lemma unique_case
    (h : unbounded β I a b)
    (hr : ¬ ∃ z : A → ℚ, value β I z = 0 ∧ ∃ i ∈ I, 0 < z i) :
    expresses β I a := by
  obtain ⟨n,_,w,hw,hw'⟩ := h 0
  obtain ⟨m,hm,y,_,hy'⟩ := h (n+1)
  let v := fun i => y i - 1*w i
  let z := fun i => ((m:ℚ)-n)⁻¹ * v i
  have hd : (n:ℝ) < m := by exact_mod_cast (show n < m by omega)
  have he : value β I z = a := by
    unfold z v
    rw [scale,subtract,hy',hw',Rat.cast_inv,Rat.cast_sub,Rat.cast_natCast,Rat.cast_natCast,
      Rat.cast_one,one_mul,show (m:ℝ)*a+b-(n*a+b) = ((m:ℝ)-n)*a by ring,
      inv_mul_cancel_left₀ (sub_pos.mpr hd).ne']
  refine ⟨z,?_,he⟩
  intro i hi
  by_contra! hz
  obtain ⟨N,hN⟩ := exists_nat_gt (w i / (-z i) + n)
  obtain ⟨k,hk,t,ht,ht'⟩ := h N
  let L := fun i => w i - ((n:ℚ)-k)*z i
  have he' : value β I L = (k:ℝ)*a+b := by
    unfold L
    rw [subtract,hw',he,Rat.cast_sub,Rat.cast_natCast,Rat.cast_natCast]
    ring
  have h₁ : w i / (-z i) < (k:ℚ)-n := by
    linarith [show (N:ℚ) ≤ k by exact_mod_cast hk]
  have h₂ := (div_lt_iff₀ (neg_pos.mpr hz)).mp h₁
  apply hr
  refine ⟨fun i => t i-1*L i,?_,i,hi,?_⟩
  · rw [subtract,ht',he',Rat.cast_one,one_mul,sub_self]
  unfold L
  linarith [ht i hi]

theorem direction (h : unbounded β I a b) : expresses β I a := by
  induction I using Finset.strongInductionOn with
  | _ I ih =>
    by_cases hr : ∃ z : A → ℚ, value β I z = 0 ∧ ∃ i ∈ I, 0 < z i
    · obtain ⟨z,hz,hp⟩ := hr
      obtain ⟨i,hi,hm⟩ := h.erase hz hp
      exact (ih _ (erase_ssubset hi) hm).extend
    exact unique_case h hr

end RationalCone
end AffineEmbeddings
