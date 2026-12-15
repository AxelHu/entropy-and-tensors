import MarkedComplexity.Sound
import MarkedComplexity.Readout

/-! The single-copy hypothesis of Conjecture 7.2.1 holds with all
signs positive; the three-copy conclusion already fails over ℤ/2. -/
namespace MarkedComplexity.Deduction
open Finset

def small : Datum where
  X := V
  I := J
  W _ := F
  r j := read (row j)

abbrev Bits := F × F × F × F
abbrev Corners := F × F × F

def vertex (j : Corners) (x : Bits) : F :=
  x.1 + j.1 * x.2.1 + j.2.1 * x.2.2.1 + j.2.2 * x.2.2.2

def box : Datum where
  X := Bits
  I := Corners
  W _ := F
  r := vertex

def allFirst : Track small box := fun _ i p ↦ i = (0 : J) ∧ p = false

theorem divisible : ∀ x : Bits, (4 : ℤ) ∣ ∑ j, ((vertex j x).val : ℤ) := by
  decide +kernel

variable {A : Type} [AddCommGroup A]

lemma at_box (f : F → A) (hf : (4 : ℤ) • (f 1 - f 0) = 0) (x : Bits) :
    ∑ j, f (vertex j x) = ∑ _j : Corners, f 0 := by
  rw [← sub_eq_zero, ← sum_sub_distrib]
  rw [sum_congr (s₂ := univ) rfl (fun j _ ↦ linear_bit f (vertex j x))]
  rw [← sum_smul]
  obtain ⟨c,h⟩ := divisible x
  rw [h,mul_comm,mul_smul,hf,smul_zero]

theorem bold_premise (A : Type) [AddCommGroup A] : Sound allFirst 1 A := by
  intro f hf
  let g : J → F → A := fun i u ↦ f i (fun _ ↦ u)
  have h4 := four g (by
    intro x
    have h := hf (fun _ ↦ x) (fun _ ↦ (0 : V))
    change (∑ i, f i (fun _ ↦ read (row i) x)) = ∑ i, f i (fun _ ↦ read (row i) 0) at h
    simpa [read] using h)
  refine ⟨fun _ y ↦ g 0 (y 0), ?_, ?_⟩
  · intro x y
    exact (at_box _ h4 (x 0)).trans (at_box _ h4 (y 0)).symm
  · rintro j _ _ ⟨rfl,rfl⟩
    refine ⟨rfl, fun y ↦ ?_⟩
    change f (0 : J) (fun _ ↦ y 0) = f (0 : J) y
    exact congrArg _ (funext fun i ↦ by rw [show i = 0 from Subsingleton.elim _ _])

lemma matched {n : ℕ} {U : Type} {f g : (Fin n → U) → A} {p : Bool}
    (h : Match p f g) (y : Fin n → U) : g y = sgn p (f y) := by
  obtain ⟨_,he⟩ := h
  exact he y

def cubic (z : Fin 3 → F) : F := z 0 * z 1 * z 2
def axes : Fin 3 → Bits := ![(0,1,0,0),(0,0,1,0),(0,0,0,1)]

theorem bold_fails : ¬Sound allFirst 3 F := by
  intro hh
  have he : Exact small (n := 3) (A := F) (fun _ ↦ cubic) := by
    exact fun x y ↦ (cube_relation (x 0) (x 1) (x 2)).trans
      (cube_relation (y 0) (y 1) (y 2)).symm
  obtain ⟨g,hg,ha⟩ := hh _ he
  have eq := hg axes (fun _ ↦ (0,0,0,0))
  have ht : ∀ j : Corners, g j = cubic := fun j ↦ funext
    (matched (ha j (0 : J) false ⟨rfl,rfl⟩))
  change (∑ j : Corners, g j (vertex j ∘ axes)) =
    ∑ j : Corners, g j (vertex j ∘ fun _ ↦ (0,0,0,0)) at eq
  simp_rw [ht] at eq
  revert eq
  decide +kernel

theorem bold : (∀ A : Type, ∀ [AddCommGroup A], Sound allFirst 1 A) ∧ ¬Proves allFirst :=
  ⟨bold_premise, fun h ↦ bold_fails (sound h _ _)⟩

end MarkedComplexity.Deduction
