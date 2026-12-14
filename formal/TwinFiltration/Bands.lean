import TwinFiltration.Charges
import TwinFiltration.Telescope

/-! A universal choice per input for all trilinear maps
annihilating the prescribed box. -/
namespace TwinFiltration
open LayerPacking
open BiasCompression Submodule
noncomputable section
variable {p : ℕ} {X Y Z W : Type*} [AddCommGroup X] [AddCommGroup Y]
  [AddCommGroup Z] [AddCommGroup W]

open SlidingPencil MixedSubstitution

variable [Finite X] [Finite Y] [Finite Z]
  {T : Tri X Y Z W} {U : Submodule ℤ X} {V : Submodule ℤ Y} {L : Submodule ℤ Z}

def rate (q : ℕ) : ℝ := 65+5600*(q:ℝ)

theorem all_bands (hp : p.Prime) (hX : Primary p X) (hY : Primary p Y)
    (hZ : Primary p Z) (hz : BoxZero T U V L) {q : ℕ}
    (c : cod p U + cod p V + cod p L ≤ 16*(2:ℝ)^q) :
    Cover p T (fun _ => True) (rate q * (cod p U + cod p V + cod p L)) := by
  let s := cod p U + cod p V + cod p L
  have high_cover : Cover p T (fun t => 16 ≤ t) ((1+5600*(q:ℝ))*s) := by
    obtain ⟨I,ci,xi⟩ := family hp U q
    obtain ⟨J,cj,yj⟩ := family hp V q
    obtain ⟨K,ck,zk⟩ := family hp L q
    refine ⟨I,J,K,by unfold s;linarith,?_⟩
    intro t ht x hx y hy z h
    rcases lt_or_ge t (16*2^q) with h'|h'
    · obtain ⟨n,hn,tu,tl⟩ := octave ht h'
      exact tower_zero hz rfl tl tu (xi n hn t tu tl x hx)
        (yj n hn t tu tl y hy) (zk n hn t tu tl z h)
    exact after_budget hp hX hY hZ hz (c.trans (by exact_mod_cast h')) _ _ _
  exact high_cover.join (low_cover hp hz (le_refl s) 16) (fun t _ => le_or_gt 16 t)
    (by unfold rate s;push_cast;linarith)

#print axioms all_bands

end
end TwinFiltration
