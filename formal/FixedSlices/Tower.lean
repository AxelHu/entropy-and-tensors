import FixedSlices.Pace

/-! A nonstationary product of common-scale finite families. -/
noncomputable section
namespace FixedSlices
open SimilarityDimension Module Filter Topology Finset
open scoped Classical
open PadicOverlap PadicOverlap.Law DiagonalOverlap DiagonalDimension
universe u
variable {A B C : Type u} [Fintype A] [Fintype B] [Fintype C]
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]



structure Tower (D : SIFS A E) (V : Submodule ℝ E) (d : ℝ) where
  time : Pace
  alph : ℕ → Type u
  [ft : ∀ n, Fintype (alph n)]
  p : ∀ i, Pack D (alph i)
  eq : ∀ i, (p i).length = time.step i
  rich : ∀ i, (p i).Wide V d (time.loss i)

attribute [instance] Tower.ft

namespace Tower
open Metric MeasureTheory
variable {D : SIFS A E} {V : Submodule ℝ E} {d : ℝ} (s : Tower D V d)

theorem exists_tower (ha : Abundant D V d) : Nonempty (Tower D V d) := by
  choose B f p hp using fun i : ℕ => ha (1/((i:ℝ)+1)) (by positivity)
  obtain ⟨m,hm,ht⟩ := repeat_slow (fun i => (p i).length)
  let time : Pace := ⟨fun i => (p (m i)).length,fun i => 1/((m i:ℝ)+1),
    fun i => (hp (m i)).1,tendsto_one_div_add_atTop_nhds_zero_nat.comp hm,ht⟩
  exact ⟨⟨time,fun i => B (m i),fun i => p (m i),fun _ => rfl,fun i => (hp (m i)).2⟩⟩

instance inhabited (n : ℕ) : Nonempty (s.alph n) :=
  Fintype.card_pos_iff.mp <| Nat.cast_pos.mp <| (Real.exp_pos _).trans_le (s.rich n).1

abbrev Path := ∀ i, s.alph i

def run (x : s.Path) : ℕ → E → E
  | 0 => id
  | n+1 => fun z => run x n ((s.p n).map (x n) z)

lemma scale (n : ℕ) : s.time.r (n+1) = s.time.r n * (s.p n).r := by
  rw [s.time.r_succ,←s.eq,Pack.length,neg_neg,Real.exp_log (s.p n).pos]

lemma dist_run (x : s.Path) (n : ℕ) (z w : E) :
    dist (s.run x n z) (s.run x n w) = s.time.r n * dist z w := by
  induction n generalizing z w with
  | zero => simp [run]
  | succ n ih =>
    rw [run,ih,s.scale,mul_assoc,dist_eq_norm,dist_eq_norm,Pack.distance]

lemma agree {x y : s.Path} {n : ℕ} (h : ∀ i < n, x i = y i) : s.run x n = s.run y n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    funext z
    rw [run,run,ih (fun i hi => h i (by omega)),h n (by omega)]

lemma remaining (x : s.Path) {n m : ℕ} (h : n ≤ m) (z : E) (hz : ‖z‖ ≤ (D.radius:ℝ)) :
    ∃ u : E, ‖u‖ ≤ (D.radius:ℝ) ∧ s.run x m z = s.run x n u := by
  induction m, h using Nat.le_induction generalizing z with
  | base => exact ⟨z,hz,rfl⟩
  | succ i _ ih => exact ih _ ((s.p i).bound (x i) hz)

lemma dist_trunc (x : s.Path) {n m : ℕ} (h : n ≤ m) :
    dist (s.run x m 0) (s.run x n 0) ≤ s.time.r n * (D.radius:ℝ) := by
  obtain ⟨u,hu,he⟩ := s.remaining x h 0 (by simp)
  rw [he,s.dist_run,dist_zero_right]
  exact mul_le_mul_of_nonneg_left hu (s.time.r_pos _).le

lemma run_in {X : Set E} (ha : ∀ a, Set.MapsTo (D.letter a) X X)
    (x : s.Path) (n : ℕ) : Set.MapsTo (s.run x n) X X := by
  induction n with
  | zero => exact Set.mapsTo_id _
  | succ n ih => exact ih.comp ((s.p n).preserves ha (x n))

end Tower
end FixedSlices
