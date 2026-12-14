import BlockDescent.Line
import BlockDescent.Closure

/-! A symmetric linearization of z^L − z^D + 1 merges two block arrays. -/
namespace BlockDescent
open Submodule Function Finset
noncomputable section
variable {H A C : Type*} [AddCommGroup H] [AddCommGroup A] [AddCommGroup C]
    {I J : Type*} [Fintype I] {B L D : ℕ}

def wheel (L D : ℕ) (w v : J → I → H) (j : Fin L × J) (i : Fin L × I) : H :=
  line L (L-1) w j i + line L (2*L-D-1) w j i - line L (2*L-1) w j i +
  (line L L v j i + line L (2*L-D) v j i)

omit [Fintype I] in
lemma flip_wheel (w v : J → I → H) : flip (wheel L D w v) = wheel L D (flip w) (flip v) := by
  ext i j
  simp [flip,wheel,line,add_comm i.1.val j.1.val]

lemma wheel_eq (F : Probe H A C) (w v : J → I → H) (x : Fin L × I → A)
    (len : 2*D < L) (h : act F (wheel L D w v) x = 0) (a : ℕ) (ha : a < L) :
    act F w (path D x (a+1)) + act F v (path D x a) = 0 := by
  ext j
  let r : Fin L := ⟨a,ha⟩
  have hr : r.val = a := rfl
  have e := congrFun h (r,j)
  simp only [act_apply,wheel,map_sub,map_add,LinearMap.sub_apply,LinearMap.add_apply,
    sum_sub_distrib,sum_add_distrib,Pi.zero_apply] at e
  rw [scan F w x r j (2*L-D-1) (by omega),scan F w x r j (2*L-1) (by omega),
    scan F v x r j L (by omega),scan F v x r j (2*L-D) (by omega)] at e
  rw [Pi.add_apply,Pi.zero_apply,show path D x a = window x (L-1-a) + window x (2*L-D-1-a) from if_pos ha,
    map_add,Pi.add_apply]
  by_cases small : a+1 < L
  · rw [scan F w x r j (L-1) (by omega),hr,high x (2*L-1-1-a) (by omega),
      map_zero,Pi.zero_apply,sub_zero,show L-1-1-a = L-1-(a+1) by omega,
      show 2*L-D-1-1-a = 2*L-D-1-(a+1) by omega] at e
    rw [path,if_pos small,map_add,Pi.add_apply]
    exact e
  · rw [blank F w x r j (L-1) (by omega),zero_add,hr,
      show 2*L-D-1-1-a = L-1-D by omega,show 2*L-1-1-a = L-1 by omega] at e
    rw [path,if_neg small,map_sub,Pi.sub_apply]
    exact e

lemma wheel_solves [Finite A] {F : Probe H A C} {w v : J → I → H}
    (large : Nat.card (I → A) ≤ B) (len : 2*B.factorial < L)
    (h : Solves F w ∨ Solves F v) : Solves F (wheel L B.factorial w v) := by
  rw [solves_iff]
  intro x hx
  have e := wheel_eq F w v x len (funext hx)
  have z := path_end _ x len
  apply path_zero _ x len
  rcases h with hw|hv
  · exact close_forward large len e z hw
  · exact close_back large len e z hv

end
end BlockDescent
