import LerayColours.Extremal

/-! Sharpness over every field in every dimension, including d=0. -/
noncomputable section
namespace LerayColours
open Finset
open scoped Classical

lemma balanced (d : ℕ) : ∃ r b : ℕ, 1 ≤ r ∧ 1 ≤ b ∧ r+b = d+2 ∧
    r*(b+1) = limit d + 1 := by
  let r := (d+3)/2
  let b := d+2-r
  have hd : d+3 = r+(b+1) := by unfold b r; omega
  have hm : b+1 = r ∨ b+1 = r+1 := by unfold b r; omega
  refine ⟨r,b,by unfold r; omega,by unfold b r; omega,by omega,?_⟩
  unfold limit
  have hh : (d+3)^2 = 4*(r*(b+1)) ∨ (d+3)^2 = 4*(r*(b+1))+1 := by
    rcases hm with hm|hm
    · left; rw [hd,hm]; ring
    right; rw [hd,hm]; ring
  have : 4 ≤ (d+3)^2 := by nlinarith
  omega

theorem sharp (k : Type*) [Field k] (d : ℕ) :
    ∃ r b, Lower (Example.K r b) ∧ Regular k (Example.K r b) d ∧
      Regular k (one (Example.K r b)) (limit d) ∧
      ∀ n < limit d, ¬Regular k (one (Example.K r b)) n := by
  obtain ⟨r,b,hr,hb,hd,he⟩ := balanced d
  obtain ⟨h,h'⟩ := Example.example_reg k hr hb hd
  refine ⟨r,b,h,h',(leray_one h h').2,?_⟩
  intro n hn
  rw [Example.tolerance r hb]
  exact boundary_class k (by simpa [Example.G] using he) hn

#print axioms sharp

end LerayColours
