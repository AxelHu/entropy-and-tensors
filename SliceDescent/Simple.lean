import SliceDescent.Leading
import SliceDescent.Profile

/-! The fixed-degree bound for slice rank over every field extension
admitting a power basis. The integer coefficient is the exact grid
constant, with the denominator cleared. -/
namespace SliceDescent
open Finset Module
noncomputable section
variable {K L : Type*} [Field K] [Field L] [Algebra K L] (b : PowerBasis K L)
variable {J : Type*} [Fintype J] {d : ℕ}
open CyclicCovers

def form (C : (Fin d → J) → K) (x : Fin d → J → K) :=
  ∑ u : Fin d → J, C u * ∏ i, x i (u i)

def extend (L : Type*) [Field L] [Algebra K L] (C : (Fin d → J) → K) (x : Fin d → J → L) :=
  ∑ u : Fin d → J, C u • ∏ i, x i (u i)

lemma extend_zero [NeZero d] (C : (Fin d → J) → K) : extend L C 0 = 0 := by
  simp [extend,zero_pow (NeZero.ne d)]

lemma form_zero [NeZero d] (C : (Fin d → J) → K) : form C 0 = 0 := by
  simp [form,zero_pow (NeZero.ne d)]

lemma read_form (C : (Fin d → J) → K) (x : Fin d → J → L) (a : Fin d → ℕ)
    (h : ∀ i u, Fits b (a i) (x i u)) (hs : ∑ i, a i < b.dim) :
    digit b (∑ i, a i) (extend L C x) = form C (fun i => ray b (a i) (x i)) := by
  rw [extend,form,map_sum]
  apply sum_congr rfl
  intro u _
  rw [map_smul,(lead_prod b univ (fun i => x i (u i)) a (fun i => h i _) hs).2]
  rfl

lemma at_flags {C : (Fin d → J) → K} {U : Fin d → Submodule L (J → L)}
    (h : Vanish (extend L C) U) {a : Fin d → ℕ} (hs : ∑ i, a i < b.dim) :
    Vanish (form C) (fun i => flag b (U i) (a i)) := by
  intro v hv
  choose x hx hw e using fun i => (on_flag b).mp (hv i)
  rw [← funext e,← read_form b C x a hw hs,h _ hx,map_zero]

theorem simple (hd : 2 ≤ d) (C : (Fin d → J) → K) :
    let m := b.dim-1
    let s : ℤ := level d m
    (d:ℤ)*s*(s+1)*sr K (form C) ≤
      2*((d:ℤ)*s-m)*((b.dim:ℤ)*sr L (extend L C)) := by
  letI : NeZero d := ⟨by omega⟩
  obtain ⟨U,hu,eq⟩ := optimal L (extend_zero C (L:=L))
  let z (i : Fin d) (j : ℕ) := cod (flag b (U i) j)
  let m := b.dim-1
  have hn : m+1 = b.dim := Nat.sub_add_cancel b.dim_pos
  have lo (a : Fin d → ℕ) (hs : ∑ i, a i = m) :
      sr K (form C) ≤ ∑ i, z i (a i) :=
    sr_le (at_flags b hu (a := a) (by omega))
  have h := descent_cost (m := m) (z := z) (k := finrank K (J → K)) hd
    (fun i _ _ => cod_le _) (fun i _ _ hi hj => cod_anti (mono b hi (by omega))) lo
  have v : ∑ i, ∑ j ∈ range (m+1), z i j = b.dim * sr L (extend L C) := by
    rw [hn,eq,bill,mul_sum]
    exact sum_congr rfl fun _ _ => flag_bill b _
  rw [v,Nat.cast_mul] at h
  exact h

end
end SliceDescent
