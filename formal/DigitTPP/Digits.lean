import DigitTPP.Small

/-! One exceptional block and three cyclically assigned digit positions. -/
namespace DigitTPP
variable {r : ℕ} {q : ℤ}

abbrev Word (r : ℕ) := Cyc r → ℤ

def Legal (q : ℤ) (x : Word r) :=
  0 ≤ x 1 ∧ x 1 ≤ q-1 ∧ ∀ t, t ≠ 1 → 1 ≤ x t ∧ x t ≤ q-2

def special (x : Word r) (t : Cyc r) := if t = 1 then 0 else x t
def single (x : Word r) (t : Cyc r) := if t = 1 then x t else 0

def X (q : ℤ) (x : Word r) (t : Cyc r) := pack q (special x t) (single x t) 0
def Y (q : ℤ) (x : Word r) (t : Cyc r) := pack q 0 (special x t) (single x t)
def Z (q : ℤ) (x : Word r) (t : Cyc r) := pack q (single x t) 0 (special x t)

def digit1 (x x' z z' : Word r) (u v w : Cyc r) :=
  special x u - special x' v + single z w - single z' u

def digit2 (x x' y y' : Word r) (u v w : Cyc r) :=
  single x u - single x' v + special y v - special y' w

def digit3 (y y' z z' : Word r) (u v w : Cyc r) :=
  single y v - single y' w + special z w - special z' u

def val (q : ℤ) (x x' y y' z z' : Word r) (u v w : Cyc r) :=
  pack q (digit1 x x' z z' u v w) (digit2 x x' y y' u v w) (digit3 y y' z z' u v w)

lemma collect (q : ℤ) (x x' y y' z z' : Word r) (u v w : Cyc r) :
    val q x x' y y' z z' u v w =
      X q x u - X q x' v + Y q y v - Y q y' w + Z q z w - Z q z' u := by
  unfold val pack digit1 digit2 digit3 X Y Z pack
  ring

structure Good (q : ℤ) (x x' y y' z z' : Word r) : Prop where
  big : 3 ≤ q
  a : Legal q x
  b : Legal q x'
  d : Legal q y
  e : Legal q y'
  f : Legal q z
  k : Legal q z'

variable {x x' y y' z z' : Word r}

lemma limits (hq : 3 ≤ q) (hx : Legal q x) (t : Cyc r) :
    0 ≤ special x t ∧ special x t ≤ q-2 ∧ 0 ≤ single x t ∧ single x t ≤ q-1 := by
  unfold special single
  by_cases e : t = 1
  · simp only [e, if_true]
    exact ⟨le_refl _, by omega, hx.1,hx.2.1⟩
  · simp only [if_neg e]
    have := hx.2.2 t e
    omega

lemma Good.box (h : Good q x x' y y' z z') (u v w : Cyc r) :
    Box q (digit1 x x' z z' u v w) ∧ Box q (digit2 x x' y y' u v w) ∧
    Box q (digit3 y y' z z' u v w) := by
  have := limits h.big h.a u
  have := limits h.big h.b v
  have := limits h.big h.d v
  have := limits h.big h.e w
  have := limits h.big h.f w
  have := limits h.big h.k u
  unfold Box digit1 digit2 digit3
  omega

end DigitTPP
