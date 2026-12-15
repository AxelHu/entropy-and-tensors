import NilpotentSystems.Descent

/-! The divided coordinate is integral only on the newly imposed locus. Treat it as a fresh variable. -/
noncomputable section
namespace NilpotentSystems
open Set Filter Subgroup Group
open scoped BigOperators Classical commutatorElement

variable {J I G : Type} [Group G] {K H : Subgroup G} {c d p n : ℕ}
  {φ : G → ZMod p} {a : G} {q : Input J → ℕ} {f : Input J → G}

lemma carried {w : J → ℕ} [Fintype J] (hw : ∀ i, 0 < w i)
    {S : Set (Input I)} {z : Input I → Input J}
    (hs : Cut c S) (hz : ∀ i, Shadow S (w i) (fun x => z x i))
    (hf : Expr w n f) (hg : ∀ x, f x ∈ H) (hr : Reads H φ)
    (ih : Solves n c K hr.rest) (ha : a ∈ H) (he : φ a = 1)
    (hk : ∀ b ∈ H, b ∈ K → φ b = 0) (hp : 0 < p)
    (hd : 0 < d) (hdc : d ≤ c) (hh : H ≤ layer G (n+d))
    (hq : Token w d q) (hv : ∀ z, (q z : ZMod p) = φ (f z)) :
    Cut c {x | x ∈ S ∧ f (z x) ∈ K} := by
  let v : Option J → ℕ
    | none => d
    | some i => w i
  let Z (x : Input I) : Input (Option J)
    | none => q (z x) / p
    | some i => z x i
  let T := {x | x ∈ S ∧ p ∣ q (z x)}
  let R (u : Input (Option J)) :=
    (a^p)^(u none) * remainder a q f (u ∘ some)
  have hT : Cut c T := hs.divisible (hq.subst hz) hdc hp
  have hv' (i : Option J) : 0 < v i := by
    cases i with
    | none => exact hd
    | some i => exact hw i
  have hZ (i : Option J) : Shadow T (v i) (fun x => Z x i) := by
    cases i with
    | none => exact (hq.subst hz).div hp
    | some i => exact (hz i).narrow (fun _ h => h.1)
  have h₀ : Expr w n (remainder a q f) := ((Expr.letter (hh ha) hq).inv).mul hf
  have h₁ : a^p ∈ layer G (n+v none) := (layer G (n+d)).pow_mem (hh ha) _
  have hR : Expr v n R := (Expr.letter h₁ (Token.coord v none)).mul
    (h₀.rename some (fun _ => rfl))
  have hrp : a^p ∈ hr.rest := by
    refine ⟨pow_mem ha _,?_⟩
    rw [hr.pow ha,he,nsmul_eq_mul,mul_one]
    exact (ZMod.natCast_eq_zero_iff _ _).2 dvd_rfl
  have hK (u) : R u ∈ hr.rest :=
    hr.rest.mul_mem (hr.rest.pow_mem hrp _) (hr.rem ha he hg hv _)
  have heq (x : Input I) (h : p ∣ q (z x)) : R (Z x) = f (z x) := by
    change (a^p)^(q (z x)/p) * ((a ^ q (z x))⁻¹ * f (z x)) = _
    rw [← pow_mul,Nat.mul_div_cancel' h,mul_inv_cancel_left]
  convert ih hv' hT hZ hR hK using 1
  ext x
  constructor
  · rintro ⟨hx,hf⟩
    have h : p ∣ q (z x) :=
      (ZMod.natCast_eq_zero_iff _ _).mp ((hv _).trans (hk _ (hg _) hf))
    exact ⟨⟨hx,h⟩,by rw [heq _ h];exact hf⟩
  · rintro ⟨⟨hx,h⟩,hv⟩
    rw [heq _ h] at hv
    exact ⟨hx,hv⟩

end NilpotentSystems
