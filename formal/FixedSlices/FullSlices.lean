import FixedSlices.Cylinder
import FixedSlices.Coding
import SimilaritySlices.Slices

/-! Full Hausdorff dimension in the compact core and in every nonempty parallel slice. -/
noncomputable section
namespace FixedSlices
open SimilarityDimension Module Filter Topology Finset
open scoped Classical
open PadicOverlap PadicOverlap.Law DiagonalOverlap DiagonalDimension
universe u
variable {A B C : Type u} [Fintype A] [Fintype B] [Fintype C]
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]



lemma prefix_lower {Z : Type*} [MetricSpace Z] [Nonempty Z] {d : ℝ}
    (B : ℕ → Type u) [∀ i, Fintype (B i)] [∀ i, Nonempty (B i)]
    (p : Pace) (hc : ∀ i, Real.exp ((d-p.loss i)*p.step i) ≤ Fintype.card (B i))
    (f : (∀ i, B i) → Z) (h : ∀ x y n, dist (f x) (f y) ≤ p.r n → ∀ i < n, x i = y i)
    {X : Set Z} (hx : ∀ x, f x ∈ X) : ENNReal.ofReal d ≤ dimH X := by
  letI : ∀ i, MeasurableSpace (B i) := fun _ => ⊤
  letI : ∀ i, MeasurableSingletonClass (B i) := fun _ => ⟨fun _ => trivial⟩
  exact thin_lower (stream B) f hx (stream_thin B p hc f h)

namespace Tower
open Metric MeasureTheory
variable {D : SIFS A E} {V : Submodule ℝ E} {d : ℝ} (s : Tower D V d)

lemma run_mod (hv : D.Stable V) (x y : s.Path) {n : ℕ}
    (h : ∀ i < n, y i ∈ (s.p i).pile V (x i)) {z w : E} (hz : z-w ∈ V) :
    s.run y n z - s.run x n w ∈ V := by
  induction n generalizing z w with
  | zero => exact hz
  | succ n ih =>
    apply ih (fun i hi => h _ (by omega))
    have hh : (s.p n).map (y n) z - (s.p n).map (x n) z ∈ V :=
      (mem_filter.mp (h n (by omega))).2 z
    rw [←sub_add_sub_cancel _ ((s.p n).map (x n) z)]
    apply V.add_mem hh
    rw [Pack.formula,Pack.formula,add_sub_add_left_eq_sub,←smul_sub,←map_sub]
    exact V.smul_mem _ ((turn_mem V _).mp ((stable_list D V hv _).symm ▸ hz))

variable [FiniteDimensional ℝ E]

lemma code_mod (hv : D.Stable V) (x y : s.Path)
    (h : ∀ i, y i ∈ (s.p i).pile V (x i)) : s.code y - s.code x ∈ V := by
  apply V.closed_of_finiteDimensional.mem_of_tendsto
    ((s.converges y 0).sub (s.converges x 0))
  exact Eventually.of_forall fun n => s.run_mod hv x y (n:=n) (fun i _ => h i) (by simp)

omit [FiniteDimensional ℝ E] in
lemma size (i : ℕ) :
    Real.exp ((d - s.time.loss i)*s.time.step i) ≤ Fintype.card (s.alph i) := by
  rw [←s.eq]; exact (s.rich i).1

lemma full : ENNReal.ofReal d ≤ dimH s.core :=
  prefix_lower s.alph s.time s.size s.code s.recover fun x => Set.mem_range_self x

lemma full_slice (hv : D.Stable V) (z : E) (hz : z ∈ s.core) :
    dimH {y ∈ s.core | y-z ∈ V} = finrank ℝ V := by
  apply le_antisymm (SIFS.slice_upper V _ z)
  obtain ⟨x,rfl⟩ := hz
  let U (i : ℕ) := (s.p i).pile V (x i)
  haveI : ∀ i, Nonempty ↥(U i) := fun i => ⟨x i,mem_filter.mpr
    ⟨mem_univ _,fun _ => by simp⟩⟩
  let f (y : ∀ i, ↥(U i)) : s.Path := fun i => y i
  rw [←ENNReal.ofReal_natCast]
  refine prefix_lower (fun i => ↥(U i)) s.time ?_ (fun y => s.code (f y)) ?_ ?_
  · intro i
    rw [←s.eq,Fintype.card_coe]
    exact (s.rich i).2 (x i)
  · exact fun u v n h i hi => Subtype.ext (s.recover _ _ _ h i hi)
  · exact fun y => ⟨Set.mem_range_self _,s.code_mod hv _ _ (fun i => (y i).2)⟩

end Tower
end FixedSlices
