import CommutingGraph.Levels

/-! At a nonzero value only finitely many scale pairs are locally possible. -/
noncomputable section
namespace CommutingGraph
open Subgroup Finset Filter
open scoped Classical BigOperators commutatorElement Topology

variable {X : Type*} [TopologicalSpace X] {φ : Profile → X}

structure Probe (φ : Profile → X) : Prop where
  cont : Continuous φ
  separates : Separates φ
  recover : ∃ (g : X → ℝ) (T : Test), Continuous g ∧ ∀ w, g (φ w) = w T

lemma id_probe : Probe (id : Profile → Profile) :=
  ⟨continuous_id,fun _ _ h he => (h edgeTest).ne (congrFun he _),
    fun w => w edgeTest,edgeTest,continuous_apply _,fun _ => rfl⟩

lemma test_probe (T : Test) : Probe (fun w : Profile => w T) :=
  ⟨continuous_apply _,fun _ _ h => (h T).ne,id,T,continuous_id,fun _ => rfl⟩

omit [TopologicalSpace X] in
lemma scale_separator (h : Separates φ) {m n : ℕ} (hm : 0 < m) (hn : 0 < n) :
    Separates (φ ∘ scale m n) :=
  fun _ _ he => h _ _ fun T => div_lt_div_of_pos_right (he T) (by positivity)

lemma law_small (A : FG) {m n : ℕ} (hm : 0 < m) (hn : 0 < n) (T : Test) :
    A.law m n T ≤ 1 / ((m*n:ℕ):ℝ) := by
  have hv := Nat.le_pow (a:=m) T.v_pos
  have he := Nat.le_pow (a:=n) T.e_pos
  refine (div_le_div_of_nonneg_right (A.bounded T)
    (show 0 ≤ (m:ℝ)^T.v * (n:ℝ)^T.e by positivity)).trans ?_
  exact one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.mul_le_mul hv he)

lemma localize (h : Probe φ) {x : X} (hx : x ∈ φ '' layer 0) (hx' : x ≠ φ 0) :
    ∃ D : ℕ, ∀ᶠ y in 𝓝 x, y ≠ φ 0 ∧ ∀ (A : FG) (m n : ℕ),
      0 < m → 0 < n → φ (A.law m n) = y → m*n ≤ D := by
  obtain ⟨g,T,hg,hr⟩ := h.recover
  have hp : 0 < g x := by
    rw [layer_zero] at hx
    obtain ⟨w,hw,rfl⟩ := hx
    rcases hw with rfl|hw
    · exact (hx' rfl).elim
    rw [hr];exact model_pos hw T
  have he : 0 < g x/2 := by positivity
  obtain ⟨D,hD⟩ := exists_nat_gt (1 / (g x/2))
  refine ⟨D,?_⟩
  filter_upwards [hg.continuousAt (x:=x) (lt_mem_nhds (half_lt_self hp))] with y hy
  change g x/2 < g y at hy
  refine ⟨fun eq => ?_,?_⟩
  · rw [eq,hr] at hy;exact he.not_gt hy
  intro A m n hm hn ha
  rw [←ha,hr] at hy
  have hl := hy.trans_le (law_small A hm hn T)
  have hb := (lt_div_comm₀ he (by positivity)).mp hl
  exact Nat.cast_le.mp (hb.trans hD).le

end CommutingGraph
