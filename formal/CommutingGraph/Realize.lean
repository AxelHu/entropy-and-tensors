import CommutingGraph.Atoms

/-! Fixed positive models and zero are attained as simultaneous limits. -/
noncomputable section
namespace CommutingGraph
open Subgroup Finset Filter
open scoped Classical BigOperators commutatorElement Topology

def realize (A : FG) (m n k : ℕ) [NeZero m] [NeZero n] :=
  bundle (A.G × ((activate m k).G × (dilute n k).G))

theorem realization (A : FG) (m n : ℕ) [NeZero m] [NeZero n] :
    Tendsto (fun k => (realize A m n k).profile) atTop (𝓝 (A.law m n)) := by
  have hm := profile_product (A:=fun k => activate m k) (B:=fun k => dilute n k)
    (vertex_limit m) (edge_limit n)
  have he : A.law m n = fun T => A.profile T * (1/(m:ℝ)^T.v * (1/(n:ℝ)^T.e)) := by
    ext; simp [FG.law,scale,div_eq_mul_inv,mul_comm]
  rw [he]
  exact profile_product (A:=fun _ => A)
    (B:=fun k => bundle ((activate m k).G × (dilute n k).G)) tendsto_const_nhds hm

lemma realization_strict (A : FG) {m n : ℕ} [NeZero m] [NeZero n] (hp : 1 < m*n)
    (k : ℕ) (T : Test) : A.law m n T < (realize A m n k).profile T := by
  have e : (realize A m n k).profile T =
      A.profile T * ((activate m k).profile T * (dilute n k).profile T) := by
    rw [←product_profile]
    exact product_profile A (bundle ((activate m k).G × (dilute n k).G)) T
  rw [e,FG.law,scale,div_eq_mul_inv,mul_inv]
  refine mul_lt_mul_of_pos_left ?_ (A.positive T)
  obtain ⟨hm,_,hm'⟩ := vertex_bounds (m:=m) T k
  obtain ⟨hn,_,hn'⟩ := edge_bounds (n:=n) T k
  rw [←one_div,←one_div]
  have hm₀ := NeZero.pos m
  have hn₀ := NeZero.pos n
  by_cases h : 1 < m
  · exact (mul_lt_mul_of_pos_right (hm' h) (by positivity)).trans_le
      (mul_le_mul_of_nonneg_left hn ((activate m k).positive T).le)
  have h₁ : 1 < n := by
    have hh := NeZero.pos m
    rw [show m = 1 by omega,one_mul] at hp
    exact hp
  exact (mul_lt_mul_of_pos_left (hn' h₁) (by positivity)).trans_le
    (mul_le_mul_of_nonneg_right hm ((dilute n k).positive T).le)

def vanish (k : ℕ) := activate (k+1) k

theorem vanishing : Tendsto (fun k => (vanish k).profile) atTop (𝓝 (0:Profile)) := by
  refine tendsto_pi_nhds.mpr fun T => ?_
  have h (k : ℕ) :
      (vanish k).profile T - 0 ≤ (1 + T.v) * (1 / ((k:ℝ)+1)) := by
    have hn : 1 ≤ (k:ℝ) + 1 := by simp
    have he : 1 / ((k:ℝ)+1)^T.v ≤ 1 / ((k:ℝ)+1) :=
      one_div_le_one_div_of_le (by positivity) (le_self_pow₀ hn T.v_pos.ne')
    have hb := (vertex_bounds (m:=k+1) T k).2.1
    rw [Nat.cast_add,Nat.cast_one] at hb
    unfold vanish
    linarith
  exact squeeze (fun k => ((vanish k).positive _).le) h
    tendsto_one_div_add_atTop_nhds_zero_nat

end CommutingGraph
