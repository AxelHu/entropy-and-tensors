import PlanarStar.Panel
import PlanarStar.Equations

/-! The local equations have no nonzero critical point. -/
namespace PlanarStar
open Finset Matrix Panel
noncomputable section
set_option maxHeartbeats 1400000

lemma nonsingular {p : Site} (hu : 0 < p.u) (hv : 0 < p.v) (ht : 0 < p.t)
    (hb : p.b = radix) {S : Scene} (h : (table p).Scales S)
    {f : Vec 4} {z : Vec 2} (hc : S.Critical f z) : f = 0 ∧ z = 0 := by
  let D := table p
  let d := D.discr f
  let g := D.aux S f z
  let a := vector (f 0) d z g
  have hs : D.value (f 0) d = f := h.value_eq f
  have ho : D.out f z g d = 0 := by
    have h₁ := h.first_zero f z hc
    have h₂ := h.second_zero f z hc
    have h₃ := h.third_zero f z
    have h₄ := h.fourth_zero f z
    unfold out
    simp only [g,d,D,h₁,h₂,h₃,h₄]
    ext i
    fin_cases i <;> rfl
  have hm : (realCell p).mulVec a = 0 := by
    ext i
    change (∑ j : Fin 10, Poly.real p (Poly.coef (perm i.val) (perm j.val))*a j) = 0
    simp only [Panel.interpret]
    change (∑ j : Fin 10, D.entry (perm i.val) (perm j.val) * vector (f 0) d z g j) = 0
    rw [D.product,hs,ho]
    rfl
  have ha : a = 0 := chamber_zero p hu hv ht hb a hm
  have h0 : f 0 = 0 := congrFun ha 7
  have hd : d = 0 := by
    ext i
    fin_cases i
    · exact congrFun ha 4
    · exact congrFun ha 5
    · exact congrFun ha 6
  constructor
  · symm
    apply Eq.trans _ hs
    rw [hd,h0]
    ext i
    cases i using Fin.cases <;> simp [value]
  · ext i
    fin_cases i
    · exact congrFun ha 8
    · exact congrFun ha 9

end
end PlanarStar
