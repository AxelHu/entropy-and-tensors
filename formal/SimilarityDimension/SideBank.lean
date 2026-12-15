import SimilarityDimension.MovingCut

/-! The entropy in m copies of the fixed projection, tied only at the coarse block record. -/

noncomputable section
namespace SimilarityDimension
open Finset
open scoped Classical
open PadicOverlap PadicOverlap.Law DiagonalOverlap DiagonalDimension

open Real MeasureTheory

variable {Ω K I : Type*} [Fintype Ω] [Fintype I]

open AffineOverlap

variable {R : Type*} (μ : Law Ω) (r : Ω → R) (Y : Ω → I → ℝ) (m : ℕ) (k k' : Ω → Ω)

def sideBank (k : Ω → Ω) :=
  mean μ (fun x => CE (words (post μ r x) m) (replica (Fin m) k) (familySum (Fin m) Y))

section
omit [Fintype I]
lemma sideBank_nn : 0 ≤ sideBank μ r Y m k := mean_nn _ fun _ => CE_nn _ _ _

lemma sideBank_cap {u : ℝ} (h : ∀ x, (words (post μ r x) m).H (familySum (Fin m) Y) ≤ u) :
    sideBank μ r Y m k ≤ u :=
  (mean_mono _ fun x => (CE_le _ _ _).trans (h x)).trans_eq (mean_const _ _)

lemma sideBank_ref (h : ∀ x y, k' x = k' y → k x = k y) :
    sideBank μ r Y m k' ≤ sideBank μ r Y m k := by
  refine mean_mono _ fun _ => CE_coarse _ _ _ _ fun x y e => ?_
  exact funext fun j => h _ _ (congrFun e j)

lemma sideBank_eq (h : ∀ x y, k x = k y → r x = r y) :
    mean μ (fun x => bill (post μ r x) Y m k) =
      m * (μ.H k - μ.H r) + sideBank μ r Y m k := by
  have he : μ.H (finer r k) = μ.H k :=
    μ.H_congr fun x y => ⟨fun e => (Prod.mk.inj e).2, fun e => Prod.ext (h x y e) e⟩
  have hf : mean μ (fun x => (post μ r x).H k) = μ.H k - μ.H r := by rw [←CE_eq,CE,he]
  unfold bill sideBank
  simp only [H_couple,replica_entropy,Fintype.card_fin,mean_add,mean_left,hf]

end
lemma lengths_price (X : Ω → I → ℝ) (h : Fits X k) {w : Ω → ℝ} (hw : Ticket k X w)
    : lengths μ k X ≤ Fintype.card I * (mean μ w + mean μ w) := by
  refine le_trans (b := ∑ _ : I, (mean μ w + mean μ w)) ?_ (by simp [mul_add])
  refine sum_le_sum fun i _ => ?_
  rw [distance_eq]
  refine ((within μ k).mono (g:=fun x y => w x+w y) fun x y hp => ?_).trans_eq ?_
  · have he := (within_cell μ k hp).symm
    refine le_trans ?_ (hw x y he i)
    exact (le_sqrt (abs_nonneg _) (abs_nonneg _)).mpr
      (by nlinarith [h x y he i,abs_nonneg (X x i-X y i)])
  rw [Pairing.add _ (fun x _ => w x) (fun _ y => w y),Pairing.first,Pairing.second]
  rfl

end SimilarityDimension
