import LerayColours.Signs

/-! Any two sign systems differ by a diagonal change of basis. -/
noncomputable section
namespace LerayColours
open Finset
open scoped Classical

variable {V : Type*} [DecidableEq V] {k : Type*} [Field k]

namespace Arrow
variable (a b : Arrow V k)

def ratio (s : Finset V) (x : V) : k := b.c s x / a.c s x

lemma diamond {s : Finset V} {x y : V} (hx : x ∈ s) (hy : y ∈ s) (hn : x ≠ y) :
    ratio a b s x * ratio a b (s.erase x) y =
      ratio a b s y * ratio a b (s.erase y) x := by
  rw [ratio,ratio,ratio,ratio,div_mul_div_comm,div_mul_div_comm,
    a.skew _ _ _ hx hy hn,b.skew _ _ _ hx hy hn,neg_div_neg_eq]

lemma unitScale (m : ℕ) :
    ∃ g : Co V k, ∀ s : Finset V, #s ≤ m → g s ≠ 0 ∧
      ∀ x ∈ s, g s = ratio a b s x * g (s.erase x) := by
  induction m with
  | zero =>
    refine ⟨fun _ => 1,fun s h => ⟨one_ne_zero,?_⟩⟩
    intro x hx
    have := card_pos.mpr ⟨x,hx⟩
    omega
  | succ m ih =>
    obtain ⟨g,hg⟩ := ih
    have h (s : Finset V) : ∃ c : k, (#s ≤ m → c = g s) ∧ (#s ≤ m+1 → c ≠ 0 ∧
        ∀ x ∈ s, c = ratio a b s x * g (s.erase x)) := by
      by_cases hs : #s ≤ m
      · exact ⟨g s,fun _ => rfl,fun _ => hg s hs⟩
      by_cases h' : #s ≤ m+1
      · obtain ⟨y,hy⟩ := card_pos.mp (show 0 < #s by omega)
        have hh (z) (hz : z ∈ s) := hg (s.erase z) (by rw [card_erase_of_mem hz]; omega)
        refine ⟨ratio a b s y * g (s.erase y),fun e => (hs e).elim,fun _ =>
          ⟨mul_ne_zero (div_ne_zero (b.nz _ _ hy) (a.nz _ _ hy)) (hh y hy).1,?_⟩⟩
        intro x hx
        by_cases hn : y = x
        · rw [hn]
        rw [(hh y hy).2 x (mem_erase.mpr ⟨Ne.symm hn,hx⟩),
          (hh x hx).2 y (mem_erase.mpr ⟨hn,hy⟩),←mul_assoc,←mul_assoc,
          diamond a b hy hx hn,erase_right_comm]
      exact ⟨g s,fun _ => rfl,fun he => (h' he).elim⟩
    choose c hc using h
    refine ⟨c, fun s hs => ⟨((hc s).2 hs).1,?_⟩⟩
    intro x hx
    rw [((hc s).2 hs).2 x hx,(hc _).1 (by rw [card_erase_of_mem hx]; omega)]

theorem transport [Fintype V] : ∃ g : Co V k, (∀ s, g s ≠ 0) ∧
    ∀ (f : Co V k) s, b.δ (g * f) s = g s * a.δ f s := by
  obtain ⟨g,hg⟩ := unitScale a b (Fintype.card V)
  refine ⟨g,fun s => (hg s (card_le_univ _)).1,?_⟩
  intro f s
  rw [δ,δ,mul_sum]
  apply sum_congr rfl
  intro x hx
  rw [Pi.mul_apply,(hg s (card_le_univ _)).2 x hx,ratio,←mul_assoc,
    ←mul_assoc,show b.c s x / a.c s x * g (s.erase x) * a.c s x =
      b.c s x * g (s.erase x) by
      rw [mul_right_comm,div_mul_cancel₀ _ (a.nz s x hx)]]

end Arrow

end LerayColours
