import DiagonalDimension.ArrayStats

/-! Remove one letter from a word and from its active coordinate schedule. -/
noncomputable section
namespace DiagonalDimension
open Finset
open scoped Classical
open PadicOverlap PadicOverlap.Law
open DiagonalOverlap

variable {A I : Type*} [Fintype A] {m n : ℕ}

def prepend (a : A) (x : W A n) : W A (n+1) := Fin.cons a x

def future (S : Mask I (n+1)) : Mask I n := fun j => S j.succ

lemma future_anti {S : Mask I (n+1)} (hs : Antitone S) : Antitone (future S) :=
  fun _ _ he => hs (Fin.succ_le_succ_iff.mpr he)

lemma mean_cons (μ : Law A) (f : W A (n+1) → ℝ) :
    mean (words μ (n+1)) f = mean μ (fun a => mean (words μ n) (fun x => f (prepend a x))) := by
  have hm : maps (indep μ (words μ n)) (words μ (n+1))
      (fun z => prepend z.1 z.2) := by
    apply maps_equiv _ _ (Fin.consEquiv (fun _ => A))
    intro z
    change μ.p z.1 * (∏ j, μ.p (z.2 j)) = ∏ i, μ.p (prepend z.1 z.2 i)
    rw [Fin.prod_univ_succ]
    simp [prepend]
  exact (hm f).symm.trans (mean_indep μ (words μ n) (fun a x => f (prepend a x)))

namespace DIFS
variable (D : DIFS A I) (S : Mask I (n+1)) (a : A) (x : W A n)

lemma B_pre : D.B (prepend a x) = D.b a + D.r a * D.B x := by
  rw [B_cons]
  simp [prepend]

lemma length_pre (i : I) :
    D.lengthAt S (prepend a x) i = D.travel i (S 0) a + D.lengthAt (future S) x i := by
  unfold lengthAt
  rw [Fin.sum_univ_succ]
  simp [future,prepend]

lemma low_pre :
    D.lowSum S (prepend a x) = D.fineInfo (S 0) a + D.lowSum (future S) x := by
  unfold lowSum
  rw [Fin.sum_univ_succ]
  simp [future,prepend]

lemma length_nn {m : ℕ} (T : Mask I m) (w : W A m) (i : I) : 0 ≤ D.lengthAt T w i :=
  sum_nonneg fun _ _ => D.travel_nn _ _ _

def Radius (R : ℕ) := ∀ a i, |D.b a i| ≤ (R:ℝ) * (1 - |D.r a i|)

lemma Radius.cap {R : ℕ} (h : D.Radius R) (i : I) : |D.B x i| ≤ R := by
  induction n with
  | zero => simp [B,trn]
  | succ n ih =>
    rw [B_cons,Pi.add_apply,Pi.mul_apply]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul]
    linarith only [h (x 0) i,mul_le_mul_of_nonneg_left (ih (fun j => x j.succ)) (abs_nonneg (D.r (x 0) i))]

lemma Radius.grouped [Fintype I] {m : ℕ} (hm : 0 < m) : (D.group hm).Radius D.radius :=
  fun _ i => D.translation_cap _ i

end DIFS

end DiagonalDimension
