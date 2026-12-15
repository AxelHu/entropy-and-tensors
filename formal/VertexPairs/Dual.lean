import VertexPairs.Table
import VertexPairs.Perturb

/-! A sharper lower bound from a twelve-support rational certificate.
The radii are vertex prices, not a common diameter. -/
noncomputable section
namespace VertexPairs.Table
set_option maxHeartbeats 2400000

abbrev Plane := EuclideanSpace ℝ (Fin 2)
def site (i : J) : Plane := WithLp.toLp 2 ![(x i:ℝ),(y i:ℝ)]

lemma distances (i j : J) : (lower i j:ℝ) ≤ dist (site i) (site j) ∧
    dist (site i) (site j) ≤ radius i + (radius j:ℝ) := by
  have eq : dist (site i) (site j)^2 = (squares i j:ℝ) := by
    rw [EuclideanSpace.dist_sq_eq,Fin.sum_univ_two]
    simp [site,squares,Real.dist_eq,sq_abs]
  have lo : (lower i j:ℝ)^2 ≤ (squares i j:ℝ) := by exact_mod_cast (checks i j).1
  have hi : (squares i j:ℝ) ≤ ((radius i:ℝ)+radius j)^2 := by exact_mod_cast (checks i j).2
  constructor
  · nlinarith [dist_nonneg (x:=site i) (y:=site j)]
  nlinarith [show 0 ≤ (radius i:ℝ)+radius j by positivity]

abbrev Copies := Σ i : J, Fin (weight i)
def index : Fin 138 ≃ Copies :=
  ((Fintype.equivFin Copies).trans (finCongr (by
    rw [Fintype.card_sigma]
    simpa only [Fintype.card_fin] using total))).symm

lemma multiplicity (f : J → ℝ) :
    (∑ i, f (index i).1) = ∑ j, (weight j:ℝ)*f j := by
  rw [index.sum_comp (fun i : Copies => f i.1),Fintype.sum_sigma]
  simp

theorem bound (c : Fin 138) (σ : Equiv.Perm (Fin 138)) :
    (133507/100000:ℝ)*(∑ i, dist (site (index i).1) (site (index (σ i)).1)) <
      2*(∑ i, dist (site (index i).1) (site (index c).1)) := by
  have hsum : (∑ i, (weight i:ℝ)*radius i) = 6896443551 := by exact_mod_cast dual
  have hu := Finset.sum_le_sum (s:=Finset.univ)
    (fun i _ => (distances (index i).1 (index (σ i)).1).2)
  rw [Finset.sum_add_distrib,Equiv.sum_comp σ (fun i => (radius (index i).1:ℝ)),
    multiplicity (fun j => (radius j:ℝ)),hsum] at hu
  have hl := Finset.sum_le_sum (s:=Finset.univ)
    (fun i _ => (distances (index i).1 (index c).1).1)
  rw [multiplicity (fun j => (lower j (index c).1:ℝ))] at hl
  have hz : (9207239960:ℝ) ≤ ∑ j, (weight j:ℝ)*lower j (index c).1 := by
    exact_mod_cast rows (index c).1
  linarith

theorem priced :
    ∃ P : Fin 138 → Plane, Function.Injective P ∧
      ∀ c (σ : Equiv.Perm (Fin 138)), (133507/100000:ℝ) *
        (∑ i, dist (P i) (P (σ i))) < 2 * (∑ i, dist (P i) (P c)) :=
  perturb_along (fun σ : Equiv.Perm (Fin 138) => σ) (fun i => site (index i).1) bound

end VertexPairs.Table
