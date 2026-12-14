import TwinFiltration.Exchange

/-! A transition between consecutive scales never needs compatible
choices of representatives. -/
namespace TwinFiltration
open LayerPacking
open BiasCompression Submodule
noncomputable section
variable {p : ℕ} {X Y Z W : Type*} [AddCommGroup X] [AddCommGroup Y]
  [AddCommGroup Z] [AddCommGroup W]

open SlidingPencil MixedSubstitution

variable {U : Submodule ℤ X} {V : Submodule ℤ Y} {L : Submodule ℤ Z}
  {m l d t e : ℕ} {T : Tri X Y Z W} {x a a' : X} {y b b' : Y} {z c c' : Z}

def level (t e : ℕ) := t-3*offset e

def jump (e : ℕ) := offset (2*e)-offset e

lemma lift_eq {x x' : X} (h : p^t • x = p^t • x') (ht : t ≤ l) :
    p^l • x = p^l • x' := by
  obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le' ht
  rw [pow_add,mul_smul,mul_smul,h]

lemma Approx.guarded (h : Approx p m t e U x a) (hr : t-12*e ≤ l) (hd : d ≤ 32*e) :
    a ∈ guard p m l d U := by
  refine ⟨?_,depth_incr _ hr h.low⟩
  have r : LinearMap.range (scale p (32*e) : X →ₗ[ℤ] X) ≤ LinearMap.range (scale p d) := by
    rintro _ ⟨v,rfl⟩
    refine ⟨p^(32*e-d) • v,?_⟩
    change p^d • (p^(32*e-d) • v) = p^(32*e) • v
    rw [←mul_smul,←pow_add,Nat.add_sub_of_le hd]
  exact (sup_le_sup_left r _) h.hi

lemma transition (h : Approx p m t e U x a) (h' : Approx p m t (2*e) U x a') :
    p^(jump e) • a ∈ guard p m (level t (2*e)) (32*e) U ∧
    a' ∈ guard p m (level t (2*e)) (32*e) U ∧
    p^(level t (2*e)+32*e) • (p^(jump e) • a) = p^(level t (2*e)+32*e) • a' := by
  refine ⟨(guard p m (level t (2*e)) (32*e) U).nsmul_mem (h.guarded (by unfold level offset;omega) le_rfl) _,
    h'.guarded (by unfold level offset;omega) (by omega),?_⟩
  apply lift_eq (t:=t) _ (by unfold level offset;omega)
  have eq : offset (2*e) = jump e + offset e := by unfold jump offset;omega
  calc
    _ = p^(jump e) • (p^t • a) := smul_comm _ _ _
    _ = p^t • (p^(offset (2*e)) • x) := by
      rw [←h.agree,eq,pow_add,mul_smul,smul_comm (p^(jump e)) (p^t)]
    _ = _ := h'.agree

lemma move (hz : BoxZero T U V L) (he : 2*e ≤ m) (ht : 16*m ≤ t)
    (xa : Approx p m t e U x a) (xa' : Approx p m t (2*e) U x a')
    (yb : Approx p m t e V y b) (yb' : Approx p m t (2*e) V y b')
    (zc : Approx p m t e L z c) (zc' : Approx p m t (2*e) L z c') :
    p^(level t e) • T a b c = p^(level t (2*e)) • T a' b' c' := by
  obtain ⟨u,u',hu⟩ := transition xa xa'
  obtain ⟨v,v',hv⟩ := transition yb yb'
  obtain ⟨w,w',hw⟩ := transition zc zc'
  refine Eq.trans ?_ (swap_three hz u u' v v' w w' hu hv hw)
  have eq : level t e = level t (2*e)+(jump e+(jump e+jump e)) := by
    unfold level jump offset;omega
  simp only [eq,map_nsmul,LinearMap.smul_apply,pow_add,mul_smul]

end
end TwinFiltration
