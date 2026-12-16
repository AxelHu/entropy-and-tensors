import PeakPressure.Inverse

/-! The open-set test, and how an interior marker rescales separation at a peak. -/
noncomputable section
open Finset
namespace PeakPressure
set_option maxHeartbeats 1200000
variable {ι : Type*}

namespace Family

def closedUnder (L : Family ι) (U : Set (ℝ × ℝ)) : Prop := ∀ i, ∀ p ∈ U, L.letter i p ∈ U

def splits (L : Family ι) (U : Set (ℝ × ℝ)) : Prop :=
  ∀ i j, ∀ p ∈ U, ∀ q ∈ U, L.letter i p = L.letter j q → i = j

def marker (L : Family ι) (K U : Set (ℝ × ℝ)) (H : List ι) (g : ℝ) : Prop :=
  ∀ p ∈ K, ∀ z, dist (L.draw H p) z < g → z ∈ U

variable {L : Family ι} {U K : Set (ℝ × ℝ)} {H : List ι} {g J : ℝ}

theorem inside (hu : L.closedUnder U) (w : List ι) {p : ℝ × ℝ} (hp : p ∈ U) :
    L.draw w p ∈ U := by
  induction w with
  | nil => exact hp
  | cons i w ih => exact hu i _ ih

theorem letter_inj (L : Family ι) (i : ι) : Function.Injective (L.letter i) := by
  intro p q h
  have ha : L.a i ≠ 0 := abs_pos.mp (by rw [L.ratioA]; exact dy_pos _)
  have hb : L.b i ≠ 0 := abs_pos.mp (by rw [L.ratioB]; exact dy_pos _)
  simp only [letter,Prod.mk.injEq,add_left_inj,mul_right_inj' ha] at h
  apply Prod.ext h.1
  have he := h.2
  rw [h.1] at he
  exact mul_left_cancel₀ hb (add_left_cancel he)

theorem distinct (hu : L.closedUnder U) (hs : L.splits U)
    {w v : List ι} (h : w.length = v.length) {p q : ℝ × ℝ}
    (hp : p ∈ U) (hq : q ∈ U) (he : L.draw w p = L.draw v q) : w = v := by
  induction w generalizing v with
  | nil => simpa using h.symm
  | cons i w ih =>
    cases v with
    | nil => simp at h
    | cons j v =>
      have hij := hs i j _ (inside hu w hp) _ (inside hu v hq) he
      subst j
      exact congrArg (List.cons i) (ih (by simpa using h) (L.letter_inj i he))

theorem conflict (hu : L.closedUnder U) (hs : L.splits U)
    (hmark : L.marker K U H g) (hg : 0 < g)
    (hj : 0 ≤ J) (hJ : ∀ i, |L.c i| ≤ dy (-L.B i) * J)
    {w v : List ι} (h : w.length = v.length) {p q : ℝ × ℝ}
    (hp : p ∈ K) (hq : q ∈ K) {t : ℝ} (ht : 0 ≤ t)
    (hscale : dy (peak L.A L.B w) * ((w.length:ℝ)*J+1)*t < g)
    (he : dist (L.draw (w++H) p) (L.draw (v++H) q) ≤ t) :
    w = v := by
  rw [draw_app,draw_app] at he
  obtain ⟨z,hz⟩ := L.onto w (L.draw v (L.draw H q))
  rw [← hz] at he
  have hm := hmark p hp z ((L.raised hj hJ w ht he).trans_lt hscale)
  exact distinct hu hs h hm (hmark q hq _ (by simpa using hg)) hz

end Family

end PeakPressure
