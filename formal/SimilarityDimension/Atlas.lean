import SimilarityDimension.FixedCut

/-! Two coordinate families, observed in alternating order with a common wallet. -/

noncomputable section
namespace SimilarityDimension
open Finset
open scoped Classical
open PadicOverlap PadicOverlap.Law DiagonalOverlap DiagonalDimension

open Real AffineOverlap
variable {Ω R I J : Type*} [Fintype Ω] [Fintype I] [Fintype J]

def amp (X : Ω → I → ℝ) (j : ℕ) (x : Ω) (i : I) := 4^j * X x i

omit [Fintype Ω] [Fintype I] in
lemma amp_gap (X : Ω → I → ℝ) (j : ℕ) (x y : Ω) (i : I) :
    |amp X j x i - amp X j y i| = 4^j * |X x i - X y i| := by
  rw [amp,amp,←mul_sub,abs_mul,abs_of_nonneg (by positivity : 0 ≤ (4:ℝ)^j)]

omit [Fintype Ω] [Fintype I] in
lemma amp_four {X : Ω → I → ℝ} {j : ℕ} {k : Ω → Ω} (h : FourFits (amp X j) k) :
    Fits (amp X (j+1)) k := by
  intro x y e i
  have hf := h x y e i
  rw [amp_gap,pow_succ',mul_assoc]
  rwa [amp_gap] at hf

omit [Fintype Ω] [Fintype I] in
lemma amp_sum (X : Ω → I → ℝ) (j m : ℕ) (x y : Fin m → Ω)
    (e : familySum (Fin m) X x = familySum (Fin m) X y) :
    familySum (Fin m) (amp X j) x = familySum (Fin m) (amp X j) y := by
  funext i
  have h := congrFun e i
  simp only [familySum,sum_apply] at h
  simp only [familySum,sum_apply,amp,←mul_sum,h]

structure Atlas (Ω R I J : Type*) [Fintype Ω] where
  μ : Law Ω
  pos : ∀ x, 0 < μ.p x
  r : Ω → R
  X : Ω → I → ℝ
  Y : Ω → J → ℝ
  w : ℕ → Ω → ℝ
  nn : ∀ j x, 0 ≤ w j x
  fits : ∀ j (k : Ω → Ω), (∀ x y, k x = k y → r x = r y) →
    Fits (amp X j) k → Fits (amp Y j) k →
      Ticket k (amp X j) (w j) ∧ Ticket k (amp Y j) (w j)

namespace Atlas

variable (D : Atlas Ω R I J)

def Cell (j : ℕ) (k : Ω → Ω) :=
  (∀ x y, k x = k y → D.r x = D.r y) ∧ Fits (amp D.X j) k ∧ Fits (amp D.Y j) k

def start (j : ℕ) := representative
  (finer D.r (finer (tags (amp D.X j)) (tags (amp D.Y j))))

omit [Fintype I] [Fintype J] in
lemma start_cell (j : ℕ) : D.Cell j (D.start j) := by
  let q := finer D.r (finer (tags (amp D.X j)) (tags (amp D.Y j)))
  refine ⟨fun x y e => (Prod.mk.inj ((representative_eq q _ _).mp e)).1,
    fun x y e i => ?_,fun x y e i => ?_⟩
  · exact same_cell (congrFun (Prod.mk.inj (Prod.mk.inj ((representative_eq q _ _).mp e)).2).1 i)
  · exact same_cell (congrFun (Prod.mk.inj (Prod.mk.inj ((representative_eq q _ _).mp e)).2).2 i)

structure Step (j m : ℕ) (k l k' : Ω → Ω) where
  move : MovingStep D.μ (D.w j) k l (amp D.X j)
  stay : FixedStep D.μ D.r D.Y m (amp D.Y j) (D.w j) l k'

lemma step {j : ℕ} (m : ℕ) {k : Ω → Ω} (h : D.Cell j k) :
    ∃ l k', Nonempty (D.Step j m k l k') ∧ D.Cell (j+1) k' := by
  obtain ⟨l,⟨hm⟩⟩ := moving_cut k (amp D.X j) D.μ h.2.1 (D.nn j) (D.fits j k h.1 h.2.1 h.2.2).1
  obtain ⟨k',hf⟩ := fixed_cut D.μ D.r D.Y m l (amp D.Y j) (D.w j)
    (fun x y e => h.2.2 x y (hm.ref _ _ e)) (fun x y e =>
      (D.fits j k h.1 h.2.1 h.2.2).2 x y (hm.ref _ _ e))
    (fun x y e => h.1 x y (hm.ref _ _ e)) (amp_sum D.Y j m)
  exact ⟨l,k',⟨⟨hm,hf⟩⟩, fun x y e => h.1 x y (hm.ref _ _ (hf.ref _ _ e)),
    fun x y e => amp_four hm.fits _ _ (hf.ref _ _ e),amp_four hf.fits⟩

end Atlas

end SimilarityDimension
