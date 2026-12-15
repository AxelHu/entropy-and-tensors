import SlitRendezvous.Columns

/-! Move six singular masses to vertices; estimate the exact inverse of the vertex matrix. -/
noncomputable section
open MeasureTheory Set Filter
namespace SlitRendezvous
set_option maxHeartbeats 1000000
variable {ι κ Ω : Type*} [Fintype ι] [Fintype κ] [MeasurableSpace Ω]


abbrev Triple := Fin 3 → ℝ
abbrev Charges := Fin 6 → ℝ

def span₃ (v : Triple) := ∑ j, v j
def undo (v : Triple) (j : Fin 3) := span₃ v / 2 - v j
def act (v : Triple) (j : Fin 3) := span₃ v - v j

lemma reverse_vertices (v : Triple) : undo (act v) = v := by
  funext j
  simp [undo,act,span₃,Fin.sum_univ_three]
  ring

lemma undo_cost (v : Triple) : weight (undo v) ≤ 3/2 * weight v := by
  unfold weight undo span₃
  simp only [Fin.sum_univ_three]
  rw [show (v 0 + v 1 + v 2)/2-v 0 = (v 1+v 2-v 0)/2 by ring,
      show (v 0 + v 1 + v 2)/2-v 1 = (v 0+v 2-v 1)/2 by ring,
      show (v 0 + v 1 + v 2)/2-v 2 = (v 0+v 1-v 2)/2 by ring]
  simp only [abs_div, abs_of_pos (show (0:ℝ)<2 by norm_num)]
  linarith [abs_sub (v 1+v 2) (v 0),abs_sub (v 0+v 2) (v 1), abs_sub (v 0+v 1) (v 2),
    abs_add_le (v 0) (v 1),abs_add_le (v 0) (v 2), abs_add_le (v 1) (v 2)]

def Triangle (d : Triple) :=
  (∀ i, 2*d i ≤ span₃ d) ∧ span₃ d ≤ 204/100

lemma undo_triangle {d : Triple} (h : Triangle d) : weight (undo d) ≤ 102/100 := by
  have hn (i : Fin 3) : |undo d i| = undo d i :=
    abs_of_nonneg (show 0 ≤ span₃ d/2 - d i by linarith [h.1 i])
  simp only [weight,hn]
  have h' := h.2
  simp only [undo,span₃,Fin.sum_univ_three] at *
  linarith

structure ContactVertices (m : Measure Ω) (b : ℝ) (q : Charges) (v : Triple) where
  d : Ω → Triple
  sign : Ω → ℝ
  residual : Fin 6 → Triple
  size : ∀ x, |sign x| ≤ 1
  triangle : ∀ x, Triangle (d x)
  move : ∀ i, weight (residual i) ≤ 2*b
  hi : ∀ j, Integrable (fun x => sign x * undo (d x) j) m
  eq : ∀ j, undo (act v) j = (∫ x, sign x * undo (d x) j ∂m) +
     ∑ i, q i * undo (residual i) j

theorem ContactVertices.bound {m : Measure Ω} [IsFiniteMeasure m] {b : ℝ}
    {q : Charges} {v : Triple} (h : ContactVertices m b q v) :
    weight v ≤ 102/100*m.real univ + 3*b*weight q := by
  let a : Triple := fun j => ∫ x, h.sign x * undo (h.d x) j ∂m
  let z : Triple := fun j => ∑ i, q i * undo (h.residual i) j
  have he : v = fun j => a j + z j := (reverse_vertices v).symm.trans (funext h.eq)
  have ha : weight a ≤ m.real univ * (102/100) := by
    refine weight_integral m (fun x j => h.sign x * undo (h.d x) j) h.hi ?_
    intro x
    rw [weight_scalar]
    exact (mul_le_of_le_one_left (weight_nn _) (h.size x)).trans (undo_triangle (h.triangle x))
  have hz : weight z ≤ weight q * (3/2*(2*b)) := by
    exact sum_bounds (fun i => undo (h.residual i)) q _ fun i =>
      (undo_cost _).trans (mul_le_mul_of_nonneg_left (h.move i) (by norm_num))
  rw [he]
  linarith [positivity_cost a z]
