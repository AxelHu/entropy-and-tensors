import ArityCost.Wiring

/-! At any input where a digit test fails, use the observed rows.
A witness can be supported entirely on the first block. -/
namespace ArityCost
open Finset Function LocalDecoder
noncomputable section
variable {p a b t L m n M : ℕ}

namespace Scale
variable (h : Scale n m b) [NeZero p]

abbrev Reader (i : Fin n) (p : ℕ) :=
  Port p (level b m i) (marked i) h.code.A (h.space p)

include h in
lemma row_le (i : Fin n) : row m i ≤ 4*b := by
  have v : row m i ≤ b :=
    (Nat.pow_le_pow_right (by have := h.pos;omega) (by omega : n-1-i.val ≤ n)).trans h.wide
  omega

lemma agree_raw (z : Fin n → ℤ) :
    dv p (4*b) (raw p h.code.A univ z -
      ∑ j, h.primeRow p (h.core p (project p h.code.N z)) j) := by
  let x := project p h.code.N z
  let r := fun j => ((x j).val:ℤ)
  have e : project p h.code.N r = x := funext fun _ => dv.uncast _
  change dv p h.code.B (raw p h.code.A univ z - raw p h.code.A univ r)
  rw [←dv.cast,Int.cast_sub,←Code.obs_project,←Code.obs_project,e]
  exact sub_self _

lemma failed (i : Fin n) (K : h.label p) (g : i ∉ h.stair.bill p (h.reads K)) :
    ∃ x : h.space p, x.2 = 0 ∧ p^h.stair.test i • x ∈ K ∧
        ¬dv p (row m i) (∑ j, (h.active i p).read x j) := by
  rw [Stair.on_bill] at g
  unfold Charge at g
  push Not at g
  obtain ⟨z,k,d⟩ := g
  refine ⟨h.core p (project p h.code.N z),rfl,?_,?_⟩
  · rw [←map_nsmul];exact k
  intro e
  change dv p (row m i) (∑ j, h.primeRow p (h.core p (project p h.code.N z)) j) at e
  have s := ((h.agree_raw z (p:=p)).weaken (h.row_le i)).add e
  rw [sub_add_cancel] at s
  exact d s

end Scale

end
end ArityCost
