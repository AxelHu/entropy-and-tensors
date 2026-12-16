import Pruning.Tree
import Pruning.Interpolation

/-! Marked moments compose, even for a subsequent pruning law chosen from the observed first output. -/
open Finset
namespace Pruning
set_option maxHeartbeats 1200000

variable {X : Type} [Fintype X]

theorem identity_kernel {μ : X → ℝ} (hp : ∀ x, 0 ≤ μ x) :
    Kernel 1 μ (.sure μ) := by
  refine ⟨fun x => ⟨hp x,id⟩,fun _ => rfl,?_⟩
  intro x s
  simp [Mix.avg]

theorem compose {μ : X → ℝ} {a b : ℝ} {L : Mix (X → ℝ)}
    (hp : ∀ x, 0 ≤ μ x) (ha : 0 < a) (hb : 0 < b) (hu : b ≤ 1)
    (h : Kernel a μ L) {f : (X → ℝ) → Mix (X → ℝ)}
    (k : L.all (fun ν => Kernel b ν (f ν))) : Kernel (a*b) μ (L.bind f) := by
  constructor
  · exact Mix.comp (Mix.join h.good k) fun _ H =>
      Mix.mono H.2.good fun _ hz => Good.trans H.1 hz
  · intro x
    rw [Mix.bind_avg, ← h.mean x]
    exact Mix.cong k fun _ w => w.mean x
  · intro x s
    rw [Mix.bind_avg, mul_assoc, ← Mix.left]
    refine (mul_le_mul_of_nonneg_left ?_ ha.le).trans (interpolate hp ha hb hu h x s)
    exact Mix.lower k fun _ w => w.pair x s

structure Plan (X I : Type) where
  read : List (X → I)
  old : ℕ
  new : ℕ
  exponent : ℝ
  pos : 0 < exponent
  small : exponent < 1
  feasible : (old:ℝ)^exponent ≤ new

variable {I : Type} [Fintype I]

def Allowed : List (Plan X I) → (X → ℝ) → Prop
  | [], _ => True
  | j :: js, μ => width j.old j.read μ ∧
      ∀ ν, Good μ ν → width j.new j.read ν → Allowed js ν

noncomputable def rate (U : List (Plan X I)) := (U.map Plan.exponent).prod

omit [Fintype X] [Fintype I] in
theorem rate_tail (j : Plan X I) (js : List (Plan X I)) :
    rate (j::js) = j.exponent * rate js := by simp [rate]

omit [Fintype X] [Fintype I] in
theorem rate_bounds (js : List (Plan X I)) : 0 < rate js ∧ rate js ≤ 1 := by
  induction js with
  | nil => simp [rate]
  | cons j js ih =>
    rw [rate_tail]
    exact ⟨mul_pos j.pos ih.1,(mul_le_of_le_one_right j.pos.le ih.2).trans j.small.le⟩

theorem cascade {μ : X → ℝ} (hp : ∀ x, 0 ≤ μ x)
    (js : List (Plan X I)) (hw : Allowed js μ) :
    ∃ L : Mix (X → ℝ), Kernel (rate js) μ L ∧
       L.all (fun ν => ∀ j ∈ js, width j.new j.read ν) := by
  classical
  induction js generalizing μ with
  | nil => exact ⟨.sure μ,identity_kernel hp,
        fun _ hj => False.elim (List.not_mem_nil hj)⟩
  | cons j js ih =>
    rw [Allowed] at hw
    obtain ⟨L,hL,wL⟩ := one_tree j.pos j.small j.feasible j.read hp hw.1
    let Q := fun ν => Good μ ν ∧ width j.new j.read ν
    have hz : L.all Q := Mix.join hL.good wL
    have hh (ν : X → ℝ) : ∃ V : Mix (X → ℝ), Q ν →
        Kernel (rate js) ν V ∧ V.all (fun z => ∀ i ∈ js, width i.new i.read z) := by
      by_cases e : Q ν
      · obtain ⟨V,k,w⟩ := ih (fun x => (e.1 x).1) (hw.2 ν e.1 e.2)
        exact ⟨V,fun _ => ⟨k,w⟩⟩
      exact ⟨.sure ν,fun h => False.elim (e h)⟩
    choose f hf using hh
    rw [rate_tail]
    refine ⟨L.bind f,compose hp j.pos (rate_bounds js).1 (rate_bounds js).2 hL
      (Mix.mono hz (fun ν h => (hf ν h).1)),?_⟩
    refine Mix.comp hz fun ν h => ?_
    obtain ⟨k,w⟩ := hf ν h
    apply Mix.mono (Mix.join k.good w)
    intro z h' i hi
    rcases List.mem_cons.mp hi with rfl|hi
    · exact width_mono h.2 (fun x => (h.1 x).1) h'.1
    exact h'.2 _ hi

end Pruning
