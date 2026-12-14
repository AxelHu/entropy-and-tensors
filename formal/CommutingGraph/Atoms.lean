import CommutingGraph.Shift
import CommutingGraph.Rare
import CommutingGraph.Counterexample
import CommutingGraph.Products

/-! Simultaneous realization of the vertex and edge scalings, always from above. -/
noncomputable section
namespace CommutingGraph
open Subgroup Finset Filter
open scoped Classical BigOperators commutatorElement Topology

def activate (m k : ℕ) [NeZero m] := bundle (Drum m (k+1))

def dilute (n k : ℕ) [NeZero n] := bundle (Heis n k)

variable {m n : ℕ} [NeZero m] [NeZero n]

lemma vertex_bounds (T : Test) (k : ℕ) :
    1 / (m:ℝ)^T.v ≤ (activate m k).profile T ∧
    (activate m k).profile T - 1 / (m:ℝ)^T.v ≤ T.v * (1/((k:ℝ)+1)) ∧
    (1 < m → 1 / (m:ℝ)^T.v < (activate m k).profile T) := by
  rw [← Drum.vertex_atom m (k+1) T]
  refine ⟨mass_le_density _ _ _,?_,?_⟩
  · rw [one_div,←Nat.cast_one (R:=ℝ),←Nat.cast_add]
    exact leak _ T.hc (Drum.shift_thin m (k+1)) (by positivity)
  intro hm
  apply mass_lt_density _ _ T.he
  intro h
  have := (Subgroup.index_eq_one.mpr h)
  rw [Drum.base_index] at this
  omega

lemma edge_bounds (T : Test) (k : ℕ) :
    1 / (n:ℝ)^T.e ≤ (dilute n k).profile T ∧
    (dilute n k).profile T - 1 / (n:ℝ)^T.e ≤ T.e * ((Heis.digits n:ℝ) / n)^k ∧
    (1 < n → 1 / (n:ℝ)^T.e < (dilute n k).profile T) := by
  rw [←Heis.edge_atom n k T]
  obtain ⟨a,b,c⟩ := relax (Heis.stable_vertical n k) T.hs
  have hw : mass ⊤ (Heis.vertical n k) T.E ∅ = (dilute n k).profile T := by
    change _ = density (Heis n k) T.E
    simp [mass,exact_weight,density,inside]
  rw [hw] at a b c
  refine ⟨a,b.trans (mul_le_mul_of_nonneg_left (Heis.rare_bound n k) (by positivity)),?_⟩
  intro hn
  apply c T.he
  intro h
  have := Heis.vert_size n k
  have he : (1:ℝ) = n := by simpa [h,size,cells_card] using this
  exact (Nat.one_lt_cast.mpr hn : (1:ℝ)<n).ne he

lemma squeeze {f g : ℕ → ℝ} {a C : ℝ} (h : ∀ k, a ≤ f k)
    (he : ∀ k, f k - a ≤ C * g k) (hg : Tendsto g atTop (𝓝 0)) :
    Tendsto f atTop (𝓝 a) := by
  have hu := (hg.const_mul C).const_add a
  rw [mul_zero,add_zero] at hu
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hu h
    (fun k => by dsimp;linarith [he k])

theorem vertex_limit (m : ℕ) [NeZero m] :
    Tendsto (fun k => (activate m k).profile) atTop (𝓝 (fun T => 1 / (m:ℝ)^T.v)) :=
  tendsto_pi_nhds.mpr fun T => squeeze (fun k => (vertex_bounds T k).1)
    (fun k => (vertex_bounds T k).2.1) tendsto_one_div_add_atTop_nhds_zero_nat

theorem edge_limit (n : ℕ) [NeZero n] :
    Tendsto (fun k => (dilute n k).profile) atTop (𝓝 (fun T => 1 / (n:ℝ)^T.e)) := by
  have hr : (Heis.digits n:ℝ) / n < 1 :=
    (div_lt_one (Nat.cast_pos.mpr (NeZero.pos _))).mpr (Nat.cast_lt.mpr (Heis.digits_lt n))
  exact tendsto_pi_nhds.mpr fun T => squeeze (fun k => (edge_bounds T k).1)
    (fun k => (edge_bounds T k).2.1) (tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) hr)

end CommutingGraph
