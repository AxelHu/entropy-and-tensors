import MarkedComplexity.Polar

namespace MarkedComplexity.Deduction
open Finset

variable {A : Type} [AddCommGroup A] {n : ℕ}
def Fits (f : Word n → A) : Prop :=
  ∃ (c : A) (h : J → Word n → A), ∀ x : Data n,
    f (project mark x) = c + ∑ j, h j (project (row j) x)

lemma fits_const (c : A) : Fits (fun _ : Word n ↦ c) :=
  ⟨c, fun _ _ ↦ 0, fun x ↦ by simp⟩

lemma Fits.add {f g : Word n → A} (h : Fits f) (k : Fits g) :
    Fits (fun z ↦ f z + g z) := by
  obtain ⟨a,r,hr⟩ := h
  obtain ⟨b,s,hs⟩ := k
  refine ⟨a+b,fun j z ↦ r j z + s j z, fun x ↦ ?_⟩
  dsimp only
  rw [hr,hs,sum_add_distrib]
  abel

lemma Fits.sub {f g : Word n → A} (h : Fits f) (k : Fits g) :
    Fits (fun z ↦ f z - g z) := by
  obtain ⟨a,r,hr⟩ := h
  obtain ⟨b,s,hs⟩ := k
  refine ⟨a-b,fun j z ↦ r j z - s j z, fun x ↦ ?_⟩
  dsimp only
  rw [hr,hs,sum_sub_distrib]
  abel

def Halves (A : Type) [AddCommGroup A] : Prop := ∀ a : A, ∃ b : A, b + b = a

def Scans (a : Word n → F) : Prop :=
  a 0 = 0 ∧ ∀ x : Data n, ∃ y, ∀ r, a (project r x) = read r y

lemma scans_at (i : Fin n) : Scans (fun x ↦ x i) :=
  ⟨rfl,fun x ↦ ⟨x i,fun _ ↦ rfl⟩⟩

lemma scans_pair (i j : Fin n) : Scans (fun x ↦ x i + x j) := by
  refine ⟨zero_add _,fun x ↦ ⟨x i + x j,fun r ↦ ?_⟩⟩
  simp only [project,read,Pi.add_apply]
  ring

def val (a : A) (z : F) : A := (z.val : ℤ) • a

lemma val_zero (a : A) : val a 0 = 0 := by simp [val]

lemma val_one (a : A) : val a 1 = a := by
  unfold val
  rw [show (1 : F).val = 1 by rfl]
  simp

lemma fits_val (hd : Halves A) {a : Word n → F} (ha : Scans a)
    (b : A) (hb : (4 : ℤ) • b = 0) : Fits (fun z ↦ val b (a z)) := by
  obtain ⟨t,ht⟩ := hd b
  let l : ℤ →+ A := AddMonoidHom.mk' (fun k ↦ k • t) (fun k r ↦ add_smul k r t)
  have hl : l (8 : ℕ) = 0 := by
    change (↑(8 : ℕ) : ℤ) • t = 0
    rw [show (↑(8 : ℕ) : ℤ) = 4 * 2 by decide,mul_smul,two_smul,ht,hb]
  let u := ZMod.lift 8 (A := A) ⟨l,hl⟩
  have hu : ∀ z, u (2 * bit z) = val b z := by
    intro z
    rcases binary z with rfl|rfl
    · simp [bit,val]
    · rw [val_one, show 2 * bit 1 = ((2 : ℤ) : ZMod 8) by decide]
      unfold u
      rw [ZMod.lift_coe]
      exact (two_smul ℤ t).trans ht
  refine ⟨0,fun j z ↦ u (coeff j * bit (a z)),fun x ↦ ?_⟩
  obtain ⟨y,hy⟩ := ha.2 x
  dsimp only
  rw [← hu,hy]
  have e := parity y
  unfold Ident at e
  rw [e,map_sum,zero_add]
  exact sum_congr rfl fun j _ ↦ by rw [hy]

lemma fits_product (hd : Halves A) (i j : Fin n) (a : A)
    (ha : a + a = 0) : Fits (fun z : Word n ↦ val a (z i * z j)) := by
  obtain ⟨b,hb⟩ := hd a
  have h4 : (4 : ℤ) • b = 0 := by
    rw [show (4 : ℤ) = 2 * 2 by decide,mul_smul,two_smul ℤ b,hb,two_smul,ha]
  have e : ∀ x y : F, val a (x*y) = val b x + val b y - val b (x+y) := by
    intro x y
    rcases binary x with rfl|rfl <;> rcases binary y with rfl|rfl <;>
      simp [show (1:F) + 1 = 0 by decide,val_one,val_zero,hb]
  simp_rw [e]
  exact ((fits_val hd (scans_at i) b h4).add
    (fits_val hd (scans_at j) b h4)).sub (fits_val hd (scans_pair i j) b h4)

end MarkedComplexity.Deduction
