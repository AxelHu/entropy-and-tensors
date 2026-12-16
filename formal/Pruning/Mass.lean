import Pruning.Branch
import Pruning.Independent

/-! Finite masses, partition by an observation, and a marked-point moment bound. -/
open Finset
namespace Pruning
set_option maxHeartbeats 1200000

open scoped Classical
variable {X I : Type}

def Good (μ ν : X → ℝ) : Prop := ∀ x, 0 ≤ ν x ∧ (μ x = 0 → ν x = 0)

theorem Good.trans {μ ν ξ : X → ℝ} (h : Good μ ν) (e : Good ν ξ) : Good μ ξ :=
  fun x => ⟨(e x).1,fun hx => (e x).2 ((h x).2 hx)⟩

noncomputable def cut (d : X → I) (μ : X → ℝ) (i : I) (x : X) := if d x = i then μ x else 0

noncomputable def pack (d : X → I) (g : I → ℝ) (v : I → X → ℝ) (x : X) := g (d x) * v (d x) x

theorem pack_good {d : X → I} {μ : X → ℝ} {g : I → ℝ} {v : I → X → ℝ}
    (hg : ∀ i, 0 ≤ g i) (hv : ∀ i, Good (cut d μ i) (v i)) :
    Good μ (pack d g v) := by
  intro x
  refine ⟨mul_nonneg (hg _) (hv _ x).1,?_⟩
  intro hz
  have e := (hv (d x) x).2 (by simp [cut,hz])
  simp [pack,e]

theorem cut_pos {d : X → I} {μ : X → ℝ} (hm : ∀ x, 0 ≤ μ x) (i : I) (x : X) :
    0 ≤ cut d μ i x := by
  rw [cut]; split <;> simp [hm x]

theorem cut_pack {d : X → I} {μ : X → ℝ} (g : I → ℝ) {v : I → X → ℝ}
    (hv : ∀ i, Good (cut d μ i) (v i)) (i : I) (x : X) :
    cut d (pack d g v) i x = g i * v i x := by
  by_cases hi : d x = i
  · simp [pack,cut,hi]
  have e := (hv i x).2 (by simp [cut,hi])
  simp [cut,hi,e]

noncomputable section

def mass (p : X → ℝ) (s : Finset X) := ∑ x ∈ s, p x

theorem mass_pos {p : X → ℝ} (hp : ∀ x, 0 ≤ p x) (s : Finset X) :
    0 ≤ mass p s := sum_nonneg (fun x _ => hp x)

theorem mass_le [Fintype X] {p : X → ℝ} (hp : ∀ x, 0 ≤ p x) (s : Finset X) :
    mass p s ≤ mass p univ := sum_le_univ_sum_of_nonneg hp

theorem mass_cut [Fintype I] (d : X → I) (μ : X → ℝ) (s : Finset X) :
    (∑ i, mass (cut d μ i) s) = mass μ s := by
  unfold mass
  rw [sum_comm]
  simp [cut]

theorem mass_pack [Fintype I] {d : X → I} {μ : X → ℝ} (g : I → ℝ)
    {v : I → X → ℝ} (hv : ∀ i, Good (cut d μ i) (v i)) (s : Finset X) :
    mass (pack d g v) s = ∑ i, g i * mass (v i) s := by
  rw [← mass_cut d (pack d g v) s]
  simp only [mass, cut_pack g hv, mul_sum]

structure Kernel [Fintype X] (a : ℝ) (μ : X → ℝ) (L : Mix (X → ℝ)) : Prop where
  good : L.all (Good μ)
  mean : ∀ x, L.avg (fun ν => ν x) = μ x
  pair : ∀ x s, a * L.avg (fun ν => ν x * mass ν s)
             ≤ μ x * (mass μ univ ^ (1-a) * mass μ s ^ a)

theorem Kernel.expect [Fintype X] {a : ℝ} {μ : X → ℝ} {L : Mix (X → ℝ)}
    (h : Kernel a μ L) (s : Finset X) : L.avg (fun ν => mass ν s) = mass μ s := by
  unfold mass
  rw [Mix.sum L s (fun ν i => ν i)]
  simp [h.mean]

theorem sure_kernel [Fintype X] {μ : X → ℝ} (hm : ∀ x, 0 ≤ μ x)
    {a : ℝ} (ha : 0 < a) (hu : a < 1) :
    Kernel a μ (.sure μ) := by
  refine ⟨fun x => ⟨hm x,id⟩,fun _ => rfl,?_⟩
  intro x s
  have ht := scaled_absorb ha hu le_rfl (mass_pos hm s) (mass_le hm s)
  rw [Real.zero_rpow ha.ne',mul_zero,zero_add,sub_zero] at ht
  rw [Mix.avg, mul_left_comm]
  exact mul_le_mul_of_nonneg_left ht (hm x)
end

end Pruning
