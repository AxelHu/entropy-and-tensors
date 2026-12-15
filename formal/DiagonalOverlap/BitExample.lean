import DiagonalOverlap.PacketBridge

/-! Nonconstant finite example of the packet theorem, with all inputs proved. -/
noncomputable section
namespace DiagonalOverlap
open Finset
open scoped Classical
open PadicOverlap PadicOverlap.Law

namespace BitExample

variable {N : ℕ}

def start (i : Fin N) := 3*i.val
abbrev Site (N : ℕ) := Fin N × Candidate 2 1
def clock (j : Site N) := start j.1 + age j.2
def sample (i : Fin N) (j : Candidate 2 1) (w : Site N → Bool) :=
  hit true (w (i,j))

theorem gaps : ordered (fun _ : Fin N => 2) (fun _ => 1) start := by
  intro i j h
  have e : i.val ≠ j.val := fun f => h (Fin.ext f)
  simp only [ends, start, one_mul]
  omega

theorem path_ones (i : Fin N) (w : Site N → Bool) :
    pathTotal (fun _ => uniform Bool) (slot clock (start i)) (sample i) w = 1 := by
  have h (j : Candidate 2 1) :
      response (fun _ => uniform Bool) (slot clock (start i) j) (sample i j) w = 1/2 := by
    have he : (i,j) ∈ slot clock (start i) j := by
      rw [slot_mem]
      exact ⟨le_rfl, Nat.lt_succ_self _⟩
    unfold response
    have hh := iid_hit (i,j) true
    simp only [sample,refresh,if_pos he]
    simpa [iid,one_div] using hh
  unfold pathTotal
  simp [h, Candidate]

abbrev Experiment (N : ℕ) :=
  Trial (fun _ : Fin N => 2) (fun _ => 1) (Site N) Bool

def value (x : Experiment N) (j : Item (fun _ : Fin N => 2) (fun _ => 1)) :=
  sample j.1 j.2 x.2

/-- A fair bit at each position, two consecutive positions per band.
The score and realized variance are both the bit read at that position.
No independence, moment or regularity hypotheses are left to discharge. -/
theorem one_bit (N : ℕ) [NeZero N] (hN : 8 ≤ N) :
    1/160 ≤ (trials (fun _ : Fin N => 2) (fun _ => 1)
      (fun _ : Site N => uniform Bool)).mass (observed value) := by
  have hz (i : Fin N) (j : Candidate 2 1) (w : Site N → Bool) :
      0 ≤ sample i j w ∧ sample i j w ≤ 1 := by
    unfold sample hit
    split <;> norm_num
  have h := observed_probability clock (@start N) (m := fun _ => 2) (n := fun _ => 1)
    (fun _ => uniform Bool) sample value
    (d := 1) (c := 1) (C := 1) (r := 1)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (fun i j w => (hz i j w).1) (fun i j w => (hz i j w).2)
  have he : 1 ≤ (1:ℝ) * (Fintype.card (Fin N) * (1/4) / 2) := by
    rw [Fintype.card_fin]
    have hn : (8:ℝ) ≤ N := by exact_mod_cast hN
    linarith
  refine le_trans ?_ (h ?_ ?_ ?_ he ?_ ?_)
  · norm_num
  · intro i j w z hw
    exact congrArg (hit true) (hw (i,j) (Nat.lt_succ_self _))
  · intro i w; rw [path_ones]; norm_num
  · intro i w; rw [path_ones]; norm_num
  · exact fun x j _ => (hz j.1 j.2 x.2).2
  · intro x i j _
    exact (one_mul _).le

end BitExample

end DiagonalOverlap
