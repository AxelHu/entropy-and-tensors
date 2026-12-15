import NilpotentSystems.Digits
import NilpotentSystems.Prime
import NilpotentSystems.Locus

/-! Prime descent: either remove a factor in the tested subgroup or pay a congruence. -/
noncomputable section
namespace NilpotentSystems
open Set Filter Subgroup Group
open scoped BigOperators Classical commutatorElement

variable {J I G : Type} [Group G] {K H : Subgroup G} {c d p n : ℕ}
  {φ : G → ZMod p} {a : G} {q : Input J → ℕ} {f : Input J → G}

def Reads.rest (hr : Reads H φ) : Subgroup G where
  carrier := {x | x ∈ H ∧ φ x = 0}
  one_mem' := ⟨one_mem _,hr.one⟩
  mul_mem' := by
    rintro x y ⟨hx,hx'⟩ ⟨hy,hy'⟩
    exact ⟨mul_mem hx hy,by rw [hr _ hx _ hy,hx',hy',zero_add]⟩
  inv_mem' := by
    rintro x ⟨hx,hx'⟩
    exact ⟨inv_mem hx,by rw [hr.inv hx,hx',neg_zero]⟩

lemma Reads.strict [Fact p.Prime] (hr : Reads H φ) (ha : a ∈ H) (he : φ a = 1) :
    hr.rest < H := by
  refine ⟨fun _ hx => hx.1,fun h => (one_ne_zero : (1:ZMod p) ≠ 0) ?_⟩
  exact he.symm.trans (h ha).2

lemma Reads.absorb (hr : Reads H φ) (hp : p.Prime) :
    (∃ a ∈ H, a ∈ K ∧ φ a = 1) ∨ (∀ a ∈ H, a ∈ K → φ a = 0) := by
  letI : Fact p.Prime := ⟨hp⟩
  by_cases h : ∀ a ∈ H, a ∈ K → φ a = 0
  · exact Or.inr h
  push Not at h
  obtain ⟨g,hg,hg',hv⟩ := h
  let n := ((φ g)⁻¹).val
  left
  refine ⟨g^n,H.pow_mem hg _,K.pow_mem hg' _,?_⟩
  rw [hr.pow hg,nsmul_eq_mul,show (n : ZMod p) = (φ g)⁻¹ by
    exact ZMod.natCast_zmod_val _,inv_mul_cancel₀ hv]

def remainder (a : G) (q : Input J → ℕ) (f : Input J → G) (z : Input J) :=
  (a ^ q z)⁻¹ * f z

lemma Reads.rem (hr : Reads H φ) (ha : a ∈ H) (he : φ a = 1)
    (hg : ∀ z, f z ∈ H) (hv : ∀ z, (q z : ZMod p) = φ (f z)) (z : Input J) :
    remainder a q f z ∈ hr.rest := by
  refine ⟨mul_mem (inv_mem (pow_mem ha _)) (hg z),?_⟩
  rw [remainder,hr _ (inv_mem (pow_mem ha _)) _ (hg z),hr.inv (pow_mem ha _),
    hr.pow ha,he,nsmul_eq_mul,mul_one,hv,neg_add_cancel]

def Solves (n c : ℕ) (K H : Subgroup G) :=
  ∀ {I J : Type} [Fintype J] {w : J → ℕ} {S : Set (Input I)} {z : Input I → Input J}
    {f : Input J → G}, (∀ i, 0 < w i) → Cut c S →
    (∀ i, Shadow S (w i) (fun x => z x i)) → Expr w n f → (∀ x, f x ∈ H) →
    Cut c {x | x ∈ S ∧ f (z x) ∈ K}

lemma absorbed {w : J → ℕ} [Fintype J] (hw : ∀ i, 0 < w i)
    {S : Set (Input I)} {z : Input I → Input J}
    (hs : Cut c S) (hz : ∀ i, Shadow S (w i) (fun x => z x i))
    (hf : Expr w n f) (hg : ∀ x, f x ∈ H) (hr : Reads H φ)
    (ih : Solves n c K hr.rest) (ha : a ∈ H) (hk : a ∈ K) (he : φ a = 1)
    (hh : H ≤ layer G (n+d)) (hq : Token w d q) (hv : ∀ z, (q z : ZMod p) = φ (f z)) :
    Cut c {x | x ∈ S ∧ f (z x) ∈ K} := by
  have h : Expr w n (remainder a q f) := ((Expr.letter (hh ha) hq).inv).mul hf
  convert ih hw hs hz h (hr.rem ha he hg hv) using 1
  ext x
  simp only [mem_setOf_eq,remainder,K.mul_mem_cancel_left (K.inv_mem (K.pow_mem hk _))]

end NilpotentSystems
