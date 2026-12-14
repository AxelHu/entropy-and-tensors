import WordSpectrum.Differences
import WordSpectrum.Sensor

/-! Any subgroup with a prescribed first diagonal has the required class bound. -/
noncomputable section
namespace WordSpectrum
open BiasSpectrum Set Filter Topology
open scoped BigOperators Classical Ordinal

open scoped commutatorElement
variable {k n : ℕ} {R : Type} [Ring R] {G : Subgroup (Square k R)ˣ}

def upper (G : Subgroup (Square k R)ˣ) := ∀ g : G, Band 1 (delta g.val)

lemma upper.step (up : upper G) {a b : ℕ} {u v : G} (hu : Band a (delta u.val))
    (hv : Band b (delta v.val)) : Band (a+b) (delta (⁅u,v⁆ : G).val) := by
  have he := delta_comm_error hu hv (up (u⁻¹*v⁻¹))
  have hh := (he.down (b:=a+b) (by omega)).add (comm_band hu hv)
  rw [sub_add_cancel] at hh
  exact hh

variable [Finite R]

lemma upper.level (up : upper G) (n : ℕ) {g : G} (hg : g ∈ lowerCentralSeries G n) :
    Band (n+1) (delta g.val) := by
  induction n generalizing g with
  | zero => exact up _
  | succ n ih =>
    let H := finiteSub (fun u : G => Band (n+2) (delta u.val))
      (by change Band (n+2) (delta (1 : (Square k R)ˣ));rw [delta_one];exact band_zero _ _ _)
      (fun _ _ h h' => delta_band h h')
    have hh : ⁅lowerCentralSeries G n,⊤⁆ ≤ H :=
      Subgroup.commutator_le.mpr fun u hu v _ => up.step (a:=n+1) (b:=1) (ih hu) (up v)
    exact hh hg

theorem upper.class_bound (up : upper G) : lowerCentralSeries G k = ⊥ := by
  apply eq_bot_iff.mpr
  intro g hg
  apply Subgroup.mem_bot.mpr
  exact Subtype.ext (Units.ext (sub_eq_zero.mp (up.level k hg).stop))

lemma upper.sensor {A : Type} [AddCommGroup A]
    (L : Square (n+1) R →+ A) {H : Subgroup (Square (n+1) R)ˣ} (uH : upper H) :
    Sensor n (fun g : H => L (delta g.val)) := by
  intro g hg v hv
  have hz := ((uH.level _ hg).mul (uH.level _ hv)).down (b:=n+2) (by omega)
  change L (delta (g.val*v.val)) = _
  rw [delta_mul,hz.stop,add_zero,map_add]

end WordSpectrum
