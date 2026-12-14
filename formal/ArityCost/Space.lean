import ArityCost.Scale

/-! Add reserve blocks of cyclic rows without changing the original observation.
Two inclusions let us test a label on either block separately. -/
namespace ArityCost
open Finset Function LocalDecoder
noncomputable section
variable {p a b t L m n M : ℕ}

namespace Scale
variable (h : Scale n m b) [NeZero p]

abbrev Slots (m : ℕ) := Fin (2*m)
abbrev Rows (m n : ℕ) := Fin (m*n)

abbrev pad (p n m b : ℕ) := Fin n → Rows m n → Cyc p (2*(m*b))

abbrev space (p : ℕ) := Input p h.code × pad p n m b

abbrev label (p : ℕ) := Submodule ℤ (h.space p)

def core (p : ℕ) : Input p h.code →ₗ[ℤ] h.space p :=
  LinearMap.inl ℤ _ _

def spare (p : ℕ) : pad p n m b →ₗ[ℤ] h.space p :=
  LinearMap.inr ℤ _ _

def see (p : ℕ) [NeZero p] : h.space p →ₗ[ℤ] Cyc p (4*b) :=
  (Code.obs p h.code).comp (LinearMap.fst ℤ _ _)

def box (p : ℕ) [NeZero p] : h.label p := (h.see p).ker

theorem onto : Surjective (h.see p) := by
  intro x
  obtain ⟨a,ha⟩ := Code.obs_onto p h.code x
  exact ⟨(a,0),ha⟩

theorem index : Nat.card (h.space p ⧸ h.box p) = p^(4*b) :=
  (Nat.card_congr (LinearMap.quotKerEquivOfSurjective _ h.onto).toEquiv).trans
    (Nat.card_zmod _)

instance (K : h.label p) : Finite (h.space p ⧸ K) :=
  Finite.of_surjective _ K.mkQ_surjective

def reads (K : h.label p) : Label p h.code := K.comap (h.core p)

lemma size_le (K : h.label p) :
    Nat.card (Input p h.code ⧸ h.reads K) ≤ Nat.card (h.space p ⧸ K) := by
  let f := K.mkQ.comp (h.core p)
  have eq : h.reads K = f.ker := by
    ext z
    change h.core p z ∈ K ↔ K.mkQ (h.core p z) = 0
    exact (Submodule.Quotient.mk_eq_zero K).symm
  rw [eq,Nat.card_congr (LinearMap.quotKerEquivRange f).toEquiv]
  exact Nat.card_le_card_of_injective _ (Submodule.subtype_injective f.range)

def marked (i : Fin n) := Iio i

def primeRow (p : ℕ) (x : h.space p) (j : Fin n) : ℤ :=
  (p:ℤ)^(h.code.A j) * ((x.1 j).val:ℤ)

lemma prime_box (x : h.space p) (hx : x ∈ h.box p) :
    dv p (4*b) (∑ j, h.primeRow p x j) := by
  let r : Fin n → ℤ := fun j => (x.1 j).val
  have e : project p h.code.N r = x.1 := funext fun _ => dv.uncast _
  exact (Code.member p h.code r).mp (e.symm ▸ (show x.1 ∈ Code.U p h.code from hx))

end Scale

end
end ArityCost
