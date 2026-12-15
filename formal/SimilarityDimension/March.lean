import SimilarityDimension.Vertical
import SimilarityDimension.OfferPrice

/-! Transporting a single weak coupling through many displacements without a Markov extension. -/

noncomputable section
namespace SimilarityDimension
open Finset
open scoped Classical
open PadicOverlap PadicOverlap.Law DiagonalOverlap DiagonalDimension

open Module Real
variable {Ω E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  (X : Ω → E) (z : E) (M : ℕ)

def error := ((M:ℝ)^2)⁻¹

def move (x y : Ω) := ‖X y - X x - z‖ ≤ error M

def pathAt (j : ℕ) (x y : Ω) := ‖X y - X x - (j:ℝ) • z‖ ≤ j * error M

def view (x : E) := (bucket ((M:ℝ)⁻¹ • x),bucket (shadow (line z) x))

def tower (j : ℕ) (x y : Ω) := ∃ u : Ω, pathAt X z M j x u ∧
    view z M (X u) = view z M (X y) ∧ bucket (X u) = bucket (X y)

lemma tower_start (x y : Ω) : tower X z M 0 x y ↔
    view z M (X y) = view z M (X x) ∧ bucket (X y) = bucket (X x) := by
  constructor
  · rintro ⟨u,h,ha,hb⟩
    have he : X u = X x := by simpa [pathAt,sub_eq_zero] using h
    rw [he] at ha hb
    exact ⟨ha.symm,hb.symm⟩
  · rintro ⟨ha,hb⟩
    exact ⟨x,by simp [pathAt],ha.symm,hb.symm⟩

omit [FiniteDimensional ℝ E] in
lemma march {j : ℕ} {x y u : Ω} (h : move X z M x y) (e : pathAt X z M j y u) :
    pathAt X z M (j+1) x u := by
  unfold pathAt at *
  unfold move at h
  rw [Nat.cast_succ,add_smul,one_smul,add_mul,one_mul]
  rw [show X u - X x - ((j:ℝ) • z + z) =
      (X u - X y - (j:ℝ) • z) + (X y - X x - z) by abel]
  exact (norm_add_le _ _).trans (add_le_add e h)

lemma tower_step (j : ℕ) (x y u : Ω) (h : move X z M x y) :
    tower X z M j y u → tower X z M (j+1) x u := by
  rintro ⟨w,he,ha,hb⟩
  exact ⟨w,march X z M h he,ha,hb⟩

lemma cumulative_error {M j : ℕ} (hj : j < M) : (j:ℝ)*error M ≤ 1 := by
  have hp : 0 < M := Nat.zero_lt_of_lt hj
  rw [error,←div_eq_mul_inv,div_le_one (by positivity)]
  exact_mod_cast (hj.le.trans (Nat.le_self_pow (by decide : 2 ≠ 0) M))

omit [FiniteDimensional ℝ E] in
lemma path_bound {x u : Ω} {j : ℕ} (hj : j < M) (h : pathAt X z M j x u) :
    ‖X u - X x - (j:ℝ) • z‖ ≤ 1 := le_trans h (cumulative_error hj)

end SimilarityDimension
