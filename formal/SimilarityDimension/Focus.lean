import SimilarityDimension.ArcPrice

/-! Projected anti-concentration for an arbitrarily oriented moving shift on a common good set. -/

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

variable {H : Subgroup (Spin E)} {δ c L : ℝ} {b k : ℕ}

def ordinary (δ h : ℝ) := (2*D.dim+δ)*h
def extended (δ h : ℝ) := (2*D.dim+2*δ)*h

def Safe (H : Subgroup (Spin E)) (δ c R C h a : ℝ) (G : W A m → Prop) : Prop :=
  pct (D.law m) (fun y => ¬ G y) ≤ exp (-(c*h)) ∧
  ∀ {n : ℕ} [Nonempty (Fin n)] {z : E}, ‖z‖ ≤ R → exp ((1-2*δ)*h) ≤ n →
    ∀ (arc : ShortArc H z R (2*(C+finrank ℝ E+R)) (exp (-h)) n)
      (U : Spin E), (mean (uniform (Fin n)) fun i => pct (D.law m) (fun y =>
          G y ∧ reaches (D.law m) (D.closeUp a) (exp (-h)) (D.extended δ h) C
            (D.closeUp a y+U (arc.g i z)))) ≤ exp (-(c*h))

theorem focus (hs : D.Strict) (hR : 0 ≤ R) (hC : 0 ≤ C) :
    ∃ δ c : ℝ, 0 < δ ∧ δ ≤ 1 ∧ 0 < c ∧
      ∀ᶠ h : ℝ in atTop, ∀ (m : ℕ) (a : ℝ), D.Ready m a h →
      ∃ G : W A m → Prop, D.Safe H δ c R C h a G := by
  obtain ⟨q,hq,hg⟩ := D.hyperplane_good hs
  let ρ := q/2
  have hρ : 0 < ρ := half_pos hq
  let δ := min (ρ/10) 1
  have hd : 0 < δ := by unfold δ; positivity
  obtain ⟨d,hd',ht⟩ := hg.enlarge (by unfold ρ;linarith : D.dim-1+ρ < D.dim-1+q)
    (D.slit (C+finrank ℝ E) R)
  obtain ⟨p,hp,hp'⟩ := D.large_ambient (sub_lt_self D.dim hd) (D.aperture (C+finrank ℝ E) R)
  obtain ⟨c,hc',hc''⟩ := exists_between
    (lt_min hp (lt_min hd' (by linarith [show δ ≤ ρ/10 from min_le_left _ _] : 0 < ρ-5*δ)))
  obtain ⟨h1,h2⟩ := lt_min_iff.mp hc''
  obtain ⟨h2,h3⟩ := lt_min_iff.mp h2
  have h4 := (crowd_pos (E:=E) (by positivity : 0 ≤ C+(4*D.radius+R))).le
  refine ⟨δ,c,hd,min_le_right _ _,hc',?_⟩
  filter_upwards [ht,hp',late_decay h1 4,arc_price h2 h3 h4 D.dim] with h ht' hp'' h5 h6
  intro m a hr
  obtain ⟨G,hG,hG'⟩ := hp'' m hr.half
  obtain ⟨Q,hQ,hQ'⟩ := hr.guard hC hR (exp_pos _).le (exp_pos _).le hG' (ht' m hr.half)
  refine ⟨Q,hQ.trans ((mul_le_mul_of_nonneg_left hG (by norm_num)).trans h5),fun {n} _ {z} hz hn arc U =>
    (hQ' hz arc U _).trans (h6 n hn)⟩

end SIFS

end SimilarityDimension
