import AffineEmbeddings.Cone

/-! Translate rational log-cone statements to and from actual finite words. -/

noncomputable section
namespace AffineEmbeddings
open Finset
open scoped Classical
namespace RationalCone
variable {A F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {I : Finset A} {β : A → ℝ} {ψ : A → Sim F} {a b : ℝ}

lemma positive_mul (x : ℚ) (hx : 0 ≤ x) :
    ∃ d : ℕ, 0 < d ∧ ∃ k : ℕ, (d:ℝ)*(x:ℝ) = k := by
  refine ⟨x.den,x.den_pos,x.num.toNat,?_⟩
  have h : (x.den:ℝ) ≠ 0 := Nat.cast_ne_zero.mpr x.den_pos.ne'
  rw [Rat.cast_def,mul_div_cancel₀ _ h]
  exact_mod_cast (Int.toNat_of_nonneg (Rat.num_nonneg.mpr hx)).symm

def logs (ψ : A → Sim F) (i : A) := Real.log (ψ i).r

lemma repeat_word (ψ : A → Sim F) (v : List A) (k : ℕ) :
    ∃ q : List A, (word ψ q).r = (word ψ v).r^k := by
  induction k with
  | zero => exact ⟨[],by simp⟩
  | succ k ih =>
    obtain ⟨q,hq⟩ := ih
    exact ⟨q++v,by rw [word_r_cat,hq,pow_succ]⟩

lemma count_log [Fintype A] (ψ : A → Sim F) (v : List A) :
    value (logs ψ) univ (fun j => v.count j) = Real.log (word ψ v).r := by
  induction v with
  | nil => simp [value]
  | cons i v ih =>
    rw [word_r_cons,Real.log_mul (ψ i).ne (word ψ v).ne,← ih,add_comm]
    simp [value,logs,List.count_cons,add_mul,sum_add_distrib]
    simp [apply_ite,ite_mul]

lemma exp_power [Fintype A] {p m : ℕ} {v : List A} (ha : 0 < a) (hb : 0 < b)
    (hp : 0 < p) (he : (a^m*b)^p = (word ψ v).r) :
    expresses (logs ψ) univ (m*Real.log a+Real.log b) := by
  refine ⟨fun j => (p:ℚ)⁻¹ * (v.count j:ℚ),fun i _ => by positivity,?_⟩
  rw [scale,count_log,← he,Real.log_pow,Real.log_mul (pow_pos ha _).ne' hb.ne',Real.log_pow,
    Rat.cast_inv,Rat.cast_natCast,inv_mul_cancel_left₀ (Nat.cast_ne_zero.mpr hp.ne')]

end RationalCone
end AffineEmbeddings
