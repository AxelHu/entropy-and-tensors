import LayerPacking.Cut

/-! Track dimensions lost in a relative cut. No choice of elementary divisors is needed. -/
namespace LayerPacking
open BiasCompression Submodule
noncomputable section
variable {p : ℕ} {X Y Z W : Type*} [AddCommGroup X] [AddCommGroup Y]
  [AddCommGroup Z] [AddCommGroup W]

variable [Finite X] {U K : Submodule ℤ X} {t : ℕ}

lemma gap_inject (A B C D : Submodule ℤ X) (t : ℕ) (hc : C ≤ D) (h : B ≤ depth p t D)
    (k : B ⊓ depth p t C ≤ A) :
    cod p A - cod p B ≤ cod p C - cod p D := by
  let f := (p^t • LinearMap.id : X →ₗ[ℤ] X)
  have hm : B.map f ≤ D := by
    rintro _ ⟨x,hx,rfl⟩
    exact h hx
  have he := rk_ker B C f
  rw [rk] at he
  have h₁ : vol ((C ⊔ B.map f : Submodule ℤ X)) ≤ vol D :=
    mono (sup_le hc hm)
  unfold cod
  rw [← sub_div,← sub_div]
  apply div_mono_p
  change B ⊓ C.comap f ≤ A at k
  linarith [mono k]

lemma cod_mod {A B C : Submodule ℤ X} (ha : A ≤ C) (hb : B ≤ C) :
    cod p (A ⊓ B) + cod p C ≤ cod p A + cod p B := by
  rw [cod,cod,cod,cod,←add_div,←add_div]
  apply div_mono_p
  linarith [modulus A B,mono (sup_le ha hb)]

def soc (p : ℕ) (U K : Submodule ℤ X) := cod p K - cod p (U ⊓ depth p 1 K)

lemma soc_le (hk : K ≤ U) (t : ℕ) :
    soc p (depth p t U) (depth p t K) ≤ soc p U K := by
  unfold soc
  apply gap_inject _ _ _ _ t (le_inf hk (fun _ hx => K.nsmul_mem hx _))
  · rw [←depth_add K t 1,add_comm,depth_add K 1 t]
    exact fun _ hx => ⟨hx.1,hx.2⟩
  exact inf_le_right

lemma drop_gap (hk : K ≤ U) : dropP p K - dropP p U ≤ soc p U K := by
  have h : U ≤ depth p 1 U := fun _ hx => U.nsmul_mem hx _
  unfold dropP soc
  linarith [cod_mod (p:=p) h (depth_mono hk 1)]

lemma soc_cost (hk : K ≤ U) (n : ℕ) :
    cod p K - cod p (U ⊓ depth p n K) ≤ (n:ℝ) * soc p U K := by
  induction n with
  | zero =>
    simp only [depth_zero, Nat.cast_zero,zero_mul]
    exact sub_nonpos.mpr (cod_anti inf_le_right)
  | succ n ih =>
    have e : cod p (U ⊓ depth p n K) - cod p (U ⊓ depth p (n+1) K) ≤ soc p U K := by
      apply gap_inject _ _ _ _ n (le_inf hk (fun _ hx => K.nsmul_mem hx _))
      · rw [show n+1=1+n by omega, depth_add K 1 n]
        intro x hx
        exact ⟨U.nsmul_mem hx.1 _,hx.2⟩
      exact fun _ hx => ⟨hx.1.1,hx.2⟩
    push_cast;linarith

end
end LayerPacking
