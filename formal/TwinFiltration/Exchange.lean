import TwinFiltration.Tower
import LayerPacking.Long

/-! A trilinear map on the guarded inputs descends through multiplication
by a larger power. This is what lets the approximations telescope. -/
namespace TwinFiltration
open LayerPacking
open BiasCompression Submodule
noncomputable section
variable {p : ℕ} {X Y Z W : Type*} [AddCommGroup X] [AddCommGroup Y]
  [AddCommGroup Z] [AddCommGroup W]

open SlidingPencil MixedSubstitution

variable {U : Submodule ℤ X} {V : Submodule ℤ Y} {L : Submodule ℤ Z}
  {m l d : ℕ} {T : Tri X Y Z W} {x x' : X} {y y' : Y} {z z' : Z}

def guard (p m l d : ℕ) (U : Submodule ℤ X) :=
  high p m d U ⊓ depth p l (U.map (scale p (2*m)))

lemma short_guard (hl : 3*m ≤ l) : depth p m U ≤ guard p m l d U := by
  exact le_inf le_sup_left ((safe U m).trans (depth_incr _ hl))

lemma short_kill (h : BoxZero T U V L)
    (hx : x ∈ guard p m l d U) (hy : y ∈ depth p m V) (hz : z ∈ depth p m L) :
    p^l • T x y z = 0 := by
  obtain ⟨u,hu,eq⟩ := mem_depth.mp hx.2
  calc
    p^l • T x y z = T (p^l • x) y z := by simp
    _ = T (p^(2*m) • u) y z := by rw [show p^l • x = p^(2*m) • u from eq.symm]
    _ = 0 := by simpa [two_mul] using scaled_zero h hu hy hz

lemma annihilate (h : BoxZero T U V L)
    (hx : x ∈ guard p m l d U) (hy : y ∈ high p m d V) (hz : z ∈ high p m d L)
    (ex : p^(l+d) • x = 0) : p^l • T x y z = 0 := by
  obtain ⟨b,hb,_,⟨v,rfl⟩,rfl⟩ := Submodule.mem_sup.mp hy
  obtain ⟨c,hc,_,⟨w,rfl⟩,rfl⟩ := Submodule.mem_sup.mp hz
  have a : ∀ z : Z, p^l • T x (p^d • v) z = 0 := by
    intro z
    calc
      _ = T (p^(l+d) • x) v z := by simp [pow_add,mul_smul]
      _ = 0 := by simp [ex]
  have a' : p^l • T x b (p^d • w) = 0 := by
    calc
      _ = T (p^(l+d) • x) b w := by simp [pow_add,mul_smul]
      _ = 0 := by simp [ex]
  change p^l • T x (b+p^d • v) (c+p^d • w) = 0
  rw [map_add (T x),LinearMap.add_apply,smul_add,a,add_zero,map_add,smul_add,a',add_zero]
  exact short_kill h hx hb hc

lemma swap_one (h : BoxZero T U V L) (hx : x ∈ guard p m l d U)
    (hx' : x' ∈ guard p m l d U) (hy : y ∈ high p m d V) (hz : z ∈ high p m d L)
    (ex : p^(l+d) • x = p^(l+d) • x') :
    p^l • T x y z = p^l • T x' y z := by
  have a := annihilate h ((guard p m l d U).sub_mem hx hx') hy hz
    (by rw [smul_sub,ex,sub_self])
  simpa only [map_sub,LinearMap.sub_apply,smul_sub,sub_eq_zero] using a

lemma swap_three (h : BoxZero T U V L)
    (hx : x ∈ guard p m l d U) (hx' : x' ∈ guard p m l d U)
    (hy : y ∈ guard p m l d V) (hy' : y' ∈ guard p m l d V)
    (hz : z ∈ guard p m l d L) (hz' : z' ∈ guard p m l d L)
    (ex : p^(l+d) • x = p^(l+d) • x')
    (ey : p^(l+d) • y = p^(l+d) • y')
    (ez : p^(l+d) • z = p^(l+d) • z') :
    p^l • T x y z = p^l • T x' y' z' := by
  have h₁ : BoxZero T.flip V U L := fun _ b _ a _ c => h _ a _ b _ c
  have h₂ : BoxZero (rotate T) L U V := fun _ c _ a _ b => h _ a _ b _ c
  exact (swap_one h hx hx' hy.1 hz.1 ex).trans
    ((swap_one h₁ hy hy' hx'.1 hz.1 ey).trans (swap_one h₂ hz hz' hx'.1 hy'.1 ez))

end
end TwinFiltration
