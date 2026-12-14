import CountableCorner.Alternating

/-! Infinitely divisible elements map into pR in the localization at p. -/
namespace CountableCorner.Power
open LayerCriterion Submodule
noncomputable section
variable {R : Type*} [CommRing R] (p : R)

def cap (k : ℕ) := Ideal.span ({p^(k+1)} : Set R)

def watch (k : ℕ) (i : I) : R :=
  if i.1 = odd k ∧ i.2 ≤ k then p^(k-i.2) else 0

def watchMap (k : ℕ) := Finsupp.linearCombination R (watch p k)

lemma watch_relation (k : ℕ) (i : I) :
    watchMap p k (rows p i) ∈ cap p k := by
  rcases i with ⟨d,n⟩
  simp only [watchMap,rows,e,gen,map_smul,map_sub,Finsupp.linearCombination_single,one_mul,
    smul_eq_mul]
  by_cases h : d = odd k
  · subst d
    rcases lt_trichotomy n k with h|h|h
    · simp only [watch,and_self,le_of_lt h,show n+1 ≤ k by omega,if_true]
      rw [show k-n = k-(n+1)+1 by omega,pow_succ',sub_self,mul_zero]
      exact (cap p k).zero_mem
    · subst n
      simp [watch,coeff,cap,Ideal.mem_span_singleton]
    simp [watch,not_le.mpr h,show ¬ n+1 ≤ k by omega]
  simp [watch,h]

def check (k : ℕ) : Label (rows p) →ₗ[R] R ⧸ cap p k :=
  (rel (rows p)).liftQ ((cap p k).mkQ.comp (watchMap p k)) (by
    apply Submodule.span_le.mpr
    rintro _ ⟨i,rfl⟩
    exact (Submodule.Quotient.mk_eq_zero _).mpr (watch_relation p k i))

lemma clears (k : ℕ) (x : Label (rows p)) :
    check p k (p^(k+1) • x) = 0 := by
  obtain ⟨y,rfl⟩ := (rel (rows p)).mkQ_surjective x
  rw [←map_smul]
  change Submodule.Quotient.mk (watchMap p k (p^(k+1) • y)) = 0
  rw [Submodule.Quotient.mk_eq_zero,map_smul,smul_eq_mul,cap,Ideal.mem_span_singleton]
  exact dvd_mul_right _ _

lemma finite_read (b : Bool) (x : I →₀ R) :
    ∃ n : ℕ, ∀ k ≥ n, odd k = b →
      aMap p (p^k) * lin p b (q (rows p) x) = aMap p (watchMap p k x) := by
  induction x using Finsupp.induction_linear with
  | zero => exact ⟨0, by simp⟩
  | add y z l r =>
    obtain ⟨i,hi⟩ := l
    obtain ⟨j,hj⟩ := r
    exact ⟨max i j,fun k hk o => by
      simp only [map_add,mul_add,hi k (le_of_max_le_left hk) o,hj k (le_of_max_le_right hk) o]⟩
  | single i c =>
    refine ⟨i.2,fun k hk o => ?_⟩
    have e : Finsupp.single i c = c • gen R i := by simp [gen]
    rw [e,map_smul,map_smul,map_smul,smul_eq_mul,map_mul]
    change _ * _ • lin p b (v _ i) = _
    rw [lin_at,Algebra.smul_def]
    simp only [watchMap,gen,Finsupp.linearCombination_single,one_smul,watch,o,hk,and_true,score]
    by_cases a : i.1 = b
    · rw [if_pos a,if_pos a]
      have t := pair p i.2
      calc
        _ = aMap p c * aMap p (p^(k-i.2)) * (aMap p (p^i.2) * unitInv p ^ i.2) := by
          have g : aMap p (p^(k-i.2)) * aMap p (p^i.2) = aMap p (p^k) := by
            rw [← map_mul,←pow_add,Nat.sub_add_cancel hk]
          change _ * (aMap p c * _) = _
          rw [← g]
          ring
        _ = _ := by rw [t,mul_one]
    simp [a]

end
end CountableCorner.Power
