import GuardedDuality.View
import Mathlib.Logic.Equiv.Fin.Basic

/-! # Exact finite codings (not source-coding limits)

A quasi-uniform pair is a rectangular set of states after relabeling
the fibers. A cyclic interval preserves an exact uniform digit word;
a separate tag loses at most one binary flag per main participant.
-/
namespace GuardedDuality
variable {Ω Γ Λ G K : Type*}

lemma Shift.pull {z : Ω → ℕ → K} {obs : Ω → Ω → Prop} [Field K]
    {j : ℕ} (h : Shift obs z j) (e : Γ ≃ Ω) :
    Shift (fun x y => obs (e x) (e y)) (fun x => z (e x)) j := by
  intro δ
  obtain ⟨π,a⟩ := h δ
  refine ⟨(e.trans π).trans e.symm,fun x => ?_⟩
  simp only [Equiv.trans_apply, Equiv.apply_symm_apply]
  exact a (e x)

namespace Code

/-- Splitting a finite source into a visible projection and an
index in its (equinumerous) fibers. -/
def rectangle (f : Ω → Γ) (g : ∀ a : Γ, {x // f x = a} ≃ G) : Ω ≃ Γ × G :=
  (Equiv.sigmaFiberEquiv f).symm.trans (Equiv.sigmaEquivProdOfEquiv g)

lemma rectangle_fst (f : Ω → Γ) (g : ∀ a : Γ, {x // f x = a} ≃ G) (x : Ω) :
    (rectangle f g x).1 = f x := rfl

/-- Two consecutive applications split a joint observation over a
context. The target and context together determine the second label. -/
def refinePair {X : Type*} (u : Ω → X) (v : X → Γ)
    (g : ∀ a : Γ, {x // v x = a} ≃ G)
    (ℓ : ∀ a : X, {x // u x = a} ≃ Λ) : Ω ≃ (Γ × G) × Λ :=
  (rectangle u ℓ).trans ((rectangle v g).prodCongr (Equiv.refl Λ))

lemma refinePair_fst {X : Type*} (u : Ω → X) (v : X → Γ)
    (g : ∀ a : Γ, {x // v x = a} ≃ G)
    (ℓ : ∀ a : X, {x // u x = a} ≃ Λ) (x : Ω) :
    (refinePair u v g ℓ x).1 = rectangle v g (u x) := rfl

abbrev Word (K : Type*) (k : ℕ) := Fin k → K
variable {r m k : ℕ}

/-- Mixed-radix transposition. The first output is the uniform tag. -/
def tag : Fin r × Fin m ≃ Fin m × Fin r :=
  finProdFinEquiv.trans ((finCongr (Nat.mul_comm r m)).trans finProdFinEquiv.symm)

lemma tag_val (y : Fin r) (θ : Fin m) : (tag (y,θ)).1.val = (θ.val + m*y.val)/r := rfl

theorem one_flag (h : m ≤ r) (y : Fin r) (θ : Fin m) :
    (tag (y,θ)).1.val = m*y.val / r ∨ (tag (y,θ)).1.val = m*y.val / r + 1 := by
  rw [tag_val]
  have hr : 0 < r := Nat.zero_lt_of_lt y.isLt
  have a : m * y.val / r ≤ (θ.val + m*y.val)/r :=
    Nat.div_le_div_right (Nat.le_add_left _ _)
  have b : (θ.val + m*y.val)/r < m*y.val / r + 2 := by
    rw [Nat.div_lt_iff_lt_mul hr,Nat.add_mul,Nat.mul_comm _ r,two_mul]
    have u := Nat.div_add_mod (m*y.val) r
    have v := Nat.mod_lt (m*y.val) hr
    omega
  omega

variable [Field K]

def digits (w : Word K k) (i : ℕ) : K := if h : i < k then w ⟨i,h⟩ else 0

lemma free (j : ℕ) (hj : j < k) :
    Shift (fun x y : Γ × Word K k => x.1 = y.1) (fun x => digits x.2) j := by
  intro δ
  let t : Word K k := fun i => if i.val = j then δ else 0
  refine ⟨(Equiv.refl Γ).prodCongr (Equiv.addRight t),?_⟩
  rintro ⟨x,w⟩
  refine ⟨rfl,fun i hi => ?_,?_⟩
  · change digits (w + t) i = digits w i
    simp [digits,t,lt_trans hi hj,hi.ne]
  · change digits (w + t) j = digits w j + δ
    simp [digits,t,hj]

theorem tag_moves (e : Fin m ≃ Word K k) (j : ℕ) (hj : j < k) :
    Shift (fun _ _ : Fin r × Fin m => True)
      (fun x => digits (e (tag x).1)) j := by
  let p : Fin r × Fin m ≃ Fin r × Word K k :=
    tag.trans ((Equiv.prodComm _ _).trans ((Equiv.refl _).prodCongr e))
  intro δ
  obtain ⟨π,a⟩ := (free j hj).pull p δ
  exact ⟨π,fun x => ⟨trivial,(a x).2⟩⟩

variable [AddCommGroup G]

abbrev Space (Γ G Λ K : Type*) (k : ℕ) := ((Γ × G) × Λ) × Word K k

/-- Shift the label by a digit-dependent amount. This is an exact
bijection even when |G| is not a power of the digit alphabet size. -/
def interval (enc : Word K k → G) : Equiv.Perm (Space Γ G Λ K k) where
  toFun x := (((x.1.1.1, x.1.1.2 - enc x.2), x.1.2), x.2)
  invFun x := (((x.1.1.1, x.1.1.2 + enc x.2), x.1.2), x.2)
  left_inv := by rintro ⟨⟨⟨a,b⟩,c⟩,z⟩; simp
  right_inv := by rintro ⟨⟨⟨a,b⟩,c⟩,z⟩; simp

theorem interval_moves (enc : Word K k → G) (j : ℕ) (hj : j < k) :
    Shift (fun x y : Space Γ G Λ K k =>
      x.1.1.1 = y.1.1.1 ∧ x.1.1.2 - enc x.2 = y.1.1.2 - enc y.2)
      (fun x => digits x.2) j := by
  intro δ
  obtain ⟨π,a⟩ := (free j hj).pull (interval (Γ := Γ) (Λ := Λ) enc) δ
  refine ⟨π,fun x => ⟨?_,(a x).2⟩⟩
  exact Prod.mk.inj (congrArg Prod.fst (a x).1)

theorem interval_known {enc : Word K k → G} (he : Function.Injective enc) (j : ℕ) :
    Known (fun x y : Space Γ G Λ K k =>
      x.1.1.2 = y.1.1.2 ∧ x.1.1.2 - enc x.2 = y.1.1.2 - enc y.2)
      (fun x => digits x.2) j := by
  rintro x y ⟨a,b⟩
  rw [a] at b
  change digits x.2 j = digits y.2 j
  rw [he (sub_right_injective b)]

end Code
end GuardedDuality
