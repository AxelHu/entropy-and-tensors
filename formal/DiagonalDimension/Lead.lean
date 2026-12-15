import DiagonalDimension.Bernoulli

/-! Prepending a single independent digit: exact finite cylinder identities. -/
noncomputable section
namespace DiagonalDimension
open Finset
open scoped Classical
open PadicOverlap PadicOverlap.Law
open DiagonalOverlap

open Metric MeasureTheory Filter Topology

variable {A I : Type*} [Fintype A] {m n : ℕ}

variable [MeasurableSpace A]

def lead (a : A) (ω : ℕ → A) : ℕ → A
  | 0 => a
  | n+1 => ω n

omit [Fintype A] in
lemma measurable_lead (a : A) : Measurable (lead a) := by
  apply measurable_pi_lambda
  intro i
  cases i
  · exact measurable_const
  exact measurable_pi_apply _

def peel (U : Finset ℕ) := (U.erase 0).image Nat.pred

lemma peel_iff (U : Finset ℕ) (j : ℕ) : j ∈ peel U ↔ j+1 ∈ U := by
  simp only [peel,mem_image,mem_erase]
  constructor
  · rintro ⟨k,⟨hk,hk'⟩,rfl⟩
    change k.pred.succ ∈ U
    rwa [Nat.succ_pred_eq_of_pos (Nat.pos_of_ne_zero hk)]
  · intro h
    exact ⟨j+1,⟨Nat.succ_ne_zero _,h⟩,Nat.pred_succ _⟩

lemma peel_prod (f : ℕ → ENNReal) (U : Finset ℕ) :
    ∏ j ∈ U, f j = (if 0 ∈ U then f 0 else 1) * ∏ i ∈ peel U, f (i+1) := by
  have he : (peel U).image Nat.succ = U.erase 0 := by
    ext i
    cases i <;> simp [peel_iff]
  rw [←prod_image (f:=f) (show Set.InjOn Nat.succ (↑(peel U) : Set ℕ) from
    Nat.succ_injective.injOn),he]
  by_cases h : 0 ∈ U
  · rw [if_pos h,mul_prod_erase _ _ h]
  rw [if_neg h,one_mul,erase_eq_of_notMem h]

omit [Fintype A] [MeasurableSpace A] in
lemma lead_box (U : Finset ℕ) (t : ℕ → Set A) (a : A) :
    lead a ⁻¹' Set.pi (↑U : Set ℕ) t =
      if a ∈ (if 0 ∈ U then t 0 else Set.univ) then
        Set.pi (↑(peel U) : Set ℕ) (fun i => t (i+1)) else ∅ := by
  ext ω
  have he : (∀ j ∈ U, lead a ω j ∈ t j) ↔
      (0 ∈ U → a ∈ t 0) ∧ ∀ i ∈ peel U, ω i ∈ t (i+1) := by
    refine ⟨fun h => ⟨h 0,fun i hi => h (i+1) ((peel_iff U i).mp hi)⟩,?_⟩
    rintro ⟨h,h'⟩ (_|i) hi
    · exact h hi
    exact h' i ((peel_iff U i).mpr hi)
  simp only [Set.mem_preimage,Set.mem_pi,mem_coe,he]
  by_cases h : 0 ∈ U
  · by_cases hy : a ∈ t 0 <;> simp [h,hy,Set.mem_pi]
  simp [h,Set.mem_pi]

end DiagonalDimension
