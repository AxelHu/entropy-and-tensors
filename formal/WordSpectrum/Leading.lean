import WordSpectrum.Unitriangular
import WordSpectrum.Associative

/-! Higher superdiagonals disappear at the top weight; the leading polynomial is exact. -/
noncomputable section
namespace WordSpectrum
open BiasSpectrum Set Filter Topology
open scoped BigOperators Classical Ordinal

open scoped commutatorElement
variable {k a b n : ℕ} {R : Type} [Ring R]
  {U V X Y : Square k R} {G : Subgroup (Square k R)ˣ}

lemma recover_band (hu : Band a U) (he : Band (a+1) (U-X)) : Band a X := by
  have h := hu.sub (he.down (Nat.le_succ _))
  rw [sub_sub_cancel] at h
  exact h

lemma mul_error (hu : Band a U) (hv : Band b V)
    (hx : Band (a+1) (U-X)) (hy : Band (b+1) (V-Y)) :
    Band (a+b+1) (U*V-X*Y) := by
  rw [show U*V-X*Y = (U-X)*V + X*(V-Y) by noncomm_ring]
  exact ((hx.mul hv).down (by omega)).add (((recover_band hu hx).mul hy).down (by omega))

lemma bracket_error (up : upper G) {g h : G}
    (hu : Band a (delta g.val)) (hv : Band b (delta h.val))
    (hx : Band (a+1) (delta g.val-X)) (hy : Band (b+1) (delta h.val-Y)) :
    Band (a+b+1) (delta (⁅g,h⁆ : G).val - (X*Y-Y*X)) := by
  have h₁ := delta_comm_error hu hv (up (g⁻¹*h⁻¹))
  have h₂ := (mul_error hu hv hx hy).sub ((mul_error hv hu hy hx).down (by omega))
  rw [sub_sub_sub_comm] at h₂
  have hh := h₁.add h₂
  rw [sub_add_sub_cancel] at hh
  exact hh

lemma leading [Finite R] (up : upper G) (g : Fin (n+1) → G) (x : Fin (n+1) → Square k R)
    (hx : ∀ i, Band 2 (delta (g i).val - x i)) :
    Band (n+2) (delta (nest n g).val - bracket n x) := by
  induction n with
  | zero => exact hx 0
  | succ n ih =>
    rw [nest,bracket]
    have hv := up.level n (nest_mem n (fun i => g i.succ))
    have he := ih (fun i => g i.succ) (fun i => x i.succ) (fun i => hx i.succ)
    exact (bracket_error up (up _) hv (hx 0) he).down (by omega)

theorem top_bracket [Finite R] {H : Subgroup (Square (n+1) R)ˣ}
    (up : upper H) (g : Fin (n+1) → H) (x : Fin (n+1) → Square (n+1) R)
    (hx : ∀ i, Band 2 (delta (g i).val - x i)) :
    delta (nest n g).val = applySymbol (dynkin n) chain x := by
  rw [←bracket_expansion]
  exact sub_eq_zero.mp (leading up g x hx).stop

end WordSpectrum
