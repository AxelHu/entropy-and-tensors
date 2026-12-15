import SimilarityDimension.Contrast

/-! A test depending only on the reported image cell and the observed intervening word. -/

noncomputable section
namespace SimilarityDimension
open Finset
open scoped Classical
open PadicOverlap PadicOverlap.Law DiagonalOverlap DiagonalDimension

variable {A E : Type*} [Fintype A] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {m n : ℕ}

namespace SIFS
variable (D : SIFS A E)

open Real Metric Topology Filter
variable {a b s t h R C α β : ℝ} {X Y : W A m → E}

open Module
variable [FiniteDimensional ℝ E]

variable {H : Subgroup (Spin E)} {δ c L : ℝ} {k : ℕ}

variable {D} {z : E} {η M : ℝ}

variable {g j l f : ℕ} {τ : ℝ} {x y u v : W A n} {V : Submodule ℝ E}

def usual (D : SIFS A E) (δ h a : ℝ) (w : W A m) :=
  Heavy (D.law m) (D.closeUp a) (exp (-h)) (D.ordinary δ h) w
def eligible (D : SIFS A E) (δ h a : ℝ) (w : W A m) :=
  Heavy (D.law m) (D.closeUp a) (exp (-h)) (D.extended δ h) w

def decision (D : SIFS A E) (V : Submodule ℝ E) (δ t τ : ℝ) (j l m : ℕ)
    (x : W A n) (S : Finset (W A n)) (ω : Window A E g) :=
  (∃ u : W A n, D.NextTo (j+l/2) x u ∧ ∃ p : W A m,
    D.usual δ (grain l) (offset j (D.L ω.2)) p ∧ D.lens t (u,ω.2,p) = ω) ∧
  ∀ y ∈ S, D.Apart V j l τ x y → ∀ v : W A n, D.NextTo (j+l/2) y v →
    ∀ q : W A m, D.lens t (v,ω.2,q) = ω →
      ¬D.eligible δ (grain l) (offset j (D.L ω.2)) q

lemma response_word (D : SIFS A E) (e : Window A E (f+k) → Prop) (x : W A n)
    (t : ℝ) (m : ℕ) :
    D.response m t e x =
    mean (D.law f) (fun w => pct (D.source k m)
      (fun r => e (D.lens t (x,cat (w,r.1),r.2)))) := by
  change pct (D.source _ _) (fun w => e (D.lens t (x,w))) = _
  rw [source,pct_prod,←maps_cat D.μ f k,mean_indep (D.law f) (D.law k) (fun w r =>
    pct (D.law m) (fun p => e (D.lens t (x,cat (w,r),p))))]
  simp_rw [source,pct_prod (D.law k)]

def distanceLabel (D : SIFS A E) (j : ℕ) (w : W A f) (r : ℝ) := offset j (D.L w*r)

omit [FiniteDimensional ℝ E] in
lemma distance_cat (D : SIFS A E) (j : ℕ) (w : W A f) (r : W A k) :
    D.distanceLabel j w (D.L r) = offset j (D.L (cat (w,r))) := by rw [L_cat];rfl

lemma accept_good {S : Finset (W A n)} (hn : ∀ y ∈ S, D.NextTo j x y)
    (ht : n*D.high+octave j+2*grain l ≤ t) (hw : 2*grain l ≤ f*D.low) (he : Even l)
    (hu : D.NextTo (j+l/2) x u) {w : W A f} {r : W A k × W A m}
    (hp : D.usual δ (grain l) (D.distanceLabel j w (D.L r.1)) r.2)
    (hg : ∀ y ∈ S, D.Apart V j l τ x y →
      ¬D.confusion δ D.blur (grain l) (D.distanceLabel j w) (D.impulse j x y w) r) :
    D.decision V δ t τ j l m x S (D.lens t (u,cat (w,r.1),r.2)) := by
  rw [distance_cat] at hp
  refine ⟨⟨u,hu,r.2,hp,rfl⟩,fun y hy ha v hv q hq hq' => hg y hy ha ?_⟩
  rw [confusion,distance_cat]
  exact ⟨q,hq',report_clash ht hw he (hn _ hy) hu hv hq.symm⟩

end SIFS

end SimilarityDimension
