import SimilarityDimension.PadBounds
import SimilarityDimension.Ramp
import SimilarityDimension.Tickets
import DiagonalDimension.Regroup

/-! Rereading a fixed suffix through every possible position, with an extra terminal letter. -/

noncomputable section
namespace SimilarityDimension
open Finset
open scoped Classical
open PadicOverlap PadicOverlap.Law DiagonalOverlap DiagonalDimension

abbrev Draw (A : Type*) (N M : ℕ) := W A N × W A M × W A 1
abbrev Slips (A : Type*) (N M : ℕ) := Fin (N+1) × Draw A N M

variable {A E : Type*} [Fintype A] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {m n : ℕ}

namespace SIFS
variable (D : SIFS A E)

open Real
variable {k : ℕ} {t K : ℝ}

variable {N M : ℕ}

def cards (N M : ℕ) := indep (D.law N) (indep (D.law M) (D.law 1))

def stem (i : Fin (N+1)) (w : Draw A N M) := cat (SimilarityDimension.front D.dummy i.val w.1,w.2.1)

def stamp (i : Fin (N+1)) (w : Draw A N M) := cat (D.stem i w,w.2.2)

def slip (K : ℝ) (i : Fin (N+1)) (w : Draw A N M) :=
  D.ticket K (D.ell (D.stem i w)) (D.ell w.2.2)

def meterStep (M : ℕ) (K : ℝ) (w : W A n) (i : ℕ) :=
  D.ramp K (D.ell (SimilarityDimension.front D.dummy (i+M) w))

lemma maps_stamp (i : Fin (N+1)) (M : ℕ) :
    maps (D.cards N M) (D.law (i.val+M+1)) (D.stamp i) := by
  have h : maps (D.cards N M) (indep (indep (D.law N) (D.law M)) (D.law 1))
      (fun x => ((x.1,x.2.1),x.2.2)) := maps_assoc _ _ _
  have hh := (maps_pair _ _ (maps_front D.dummy D.μ (show i.val ≤ N by omega))
    (maps_id (D.law M))).action (maps_cat D.μ i.val M)
  exact (h.action (maps_pair _ _ hh (maps_id (D.law 1)))).action (maps_cat _ _ _)

lemma slip_pad (K : ℝ) (i : Fin (N+1)) (w : Draw A N M) (y : W A n)
    (hn : N+M+1 ≤ n) : D.slip K i w =
    D.meterStep M K (pad (D.stamp i w) y) (i.val+1) -
    D.meterStep M K (pad (D.stamp i w) y) i.val := by
  let z := pad (D.stamp i w) y
  have h₁ := pad_first D.dummy (D.stamp i w) y (by omega)
  have h₂ : SimilarityDimension.front D.dummy (i.val+M) z = D.stem i w := by
    rw [←front_of_front D.dummy z (by omega : i.val+M ≤ i.val+M+1)]
    unfold z
    rw [h₁,stamp,front_cat]
  unfold meterStep
  rw [show i.val+1+M = i.val+M+1 by omega,h₁,h₂,slip,stamp,ell_cat,ticket]

lemma slip_floor (h₁ : M*D.high ≤ K) (h₂ : K ≤ N*D.low) (w : Draw A N M) :
    D.rebate ≤ ∑ i, D.slip K i w := by
  let f (i : ℕ) := D.ell (SimilarityDimension.front D.dummy i w.1) + D.ell w.2.1
  have h : ∃ i : ℕ, K ≤ f i := ⟨N,by
    rw [show f N = D.ell w.1 + D.ell w.2.1 by simp [f]]
    linarith [D.ell_nn w.2.1,D.low_le w.1]⟩
  let i := Nat.find h
  have hi : i ≤ N := Nat.find_min' h (by
    simp [f]
    linarith [D.ell_nn w.2.1,D.low_le w.1])
  have hstep : f i ≤ K+D.high := by
    cases he : i with
    | zero =>
      simp only [f,D.ell_start,zero_add]
      linarith [D.le_high w.2.1,D.high_pos]
    | succ j =>
      have hp : ¬K ≤ f j := Nat.find_min h (show j < i by omega)
      unfold f at hp ⊢
      linarith [D.ell_step w.1 j]
  refine le_trans ?_ (single_le_sum (f:=fun j => D.slip K j w)
    (fun j _ => D.ticket_nn _ _ _) (mem_univ (⟨i,by omega⟩:Fin (N+1))))
  change D.rebate ≤ D.slip K ⟨i,by omega⟩ w
  rw [slip,stem,ell_cat]
  exact D.ticket_fixed _ (show K ≤ f i from Nat.find_spec h) hstep

end SIFS

end SimilarityDimension
