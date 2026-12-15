import NilpotentSystems.Differentiation

/-! A central section turns a weighted group expression into a polynomial of the section weight. -/
noncomputable section
namespace NilpotentSystems
open Set Filter Subgroup Group
open scoped BigOperators Classical commutatorElement

variable {J A G : Type} [AddCommGroup A] [Group G] {H : Subgroup G}
  {w : J → ℕ} {d n : ℕ} {φ : G → A} {f : Input J → G}

def walk : List J → (Input J → A) → (Input J → A)
  | [], P => P
  | i::s, P => walk s (fwdDiff (unit i) P)

def degree (w : J → ℕ) (d : ℕ) (P : Input J → A) :=
  ∀ s : List J, d < (s.map w).sum → walk s P = 0

def Reads (H : Subgroup G) (φ : G → A) :=
  ∀ x ∈ H, ∀ y ∈ H, φ (x*y) = φ x + φ y

lemma Reads.one (h : Reads H φ) : φ 1 = 0 := by
  simpa using (h 1 (one_mem _) 1 (one_mem _))

lemma Reads.inv (h : Reads H φ) {x : G} (hx : x ∈ H) : φ x⁻¹ = -φ x := by
  apply eq_neg_of_add_eq_zero_left
  rw [←h _ (inv_mem hx) _ hx,inv_mul_cancel,h.one]

lemma Reads.sub (h : Reads H φ) {x y : G} (hx : x ∈ H) (hy : y ∈ H) :
    φ (x*y⁻¹) = φ x - φ y := by
  rw [h _ hx _ (inv_mem hy),h.inv hy,sub_eq_add_neg]

lemma Reads.pow (h : Reads H φ) {x : G} (hx : x ∈ H) (n : ℕ) : φ (x^n) = n • φ x := by
  induction n with
  | zero => rw [pow_zero,h.one,zero_smul]
  | succ n ih => rw [pow_succ,h _ (pow_mem hx _) _ hx,ih,add_smul,one_smul]

lemma Reads.walk_zero (hr : Reads H φ) (hd : ∀ x ∈ layer G (d+1), φ x = 0)
    (hf : Expr w n f) (hg : ∀ x, f x ∈ H) (s : List J)
    (hs : d < n + (s.map w).sum) : walk s (φ ∘ f) = 0 := by
  induction s generalizing n f with
  | nil =>
    simp only [List.map_nil,List.sum_nil,Nat.add_zero] at hs
    exact funext fun x => hd _ (layer_anti hs (hf.point x))
  | cons i s ih =>
    have he : fwdDiff (unit i) (φ ∘ f) = φ ∘ grad i f := by
      funext x
      exact (hr.sub (hg (x+unit i)) (hg x)).symm
    rw [walk,he]
    apply ih (hf.step i) (fun x => mul_mem (hg _) (inv_mem (hg _)))
    simpa [add_assoc] using hs

lemma Reads.degree (hr : Reads H φ) (hd : ∀ x ∈ layer G (d+1), φ x = 0)
    (hf : Expr w 0 f) (hg : ∀ x, f x ∈ H) : degree w d (φ ∘ f) :=
  fun s hs => hr.walk_zero hd hf hg s (by simpa using hs)

end NilpotentSystems
