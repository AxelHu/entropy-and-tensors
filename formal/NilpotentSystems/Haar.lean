import NilpotentSystems.Descent

/-! Uniformity via left translation, without choosing representatives of all the cosets. -/
noncomputable section
namespace NilpotentSystems
open Set Filter Subgroup Group
open scoped BigOperators Classical commutatorElement

variable {G X : Type} [Group G] [Fintype X] {H : Subgroup G}
  {M p : ℕ} [NeZero M] [NeZero p] {f : X → G}

def Haar (H : Subgroup G) (f : X → G) :=
  (∀ x, f x ∈ H) ∧ ∀ y ∈ H, ∀ r : G → ℝ, (𝔼 x, r (y * f x)) = 𝔼 x, r (f x)

lemma Haar.pull {Y : Type} [Fintype Y] (hf : Haar H f) (e : Y ≃ X) :
    Haar H (fun y => f (e y)) := by
  refine ⟨fun _ => hf.1 _,?_⟩
  intro y hy r
  rw [Fintype.expect_equiv e _ (fun x => r (y * f x)) (fun _ => rfl),
      Fintype.expect_equiv e (fun a => r (f (e a))) (fun x => r (f x)) (fun _ => rfl)]
  exact hf.2 _ hy _

lemma Haar.uniform [Fintype G] [Nonempty X] (hf : Haar ⊤ f) (r : G → ℝ) :
    (𝔼 x, r (f x)) = 𝔼 y, r y := by
  have h₁ (y : G) := hf.2 y (mem_top _) r
  have h₂ (x : X) : (𝔼 y, r (y * f x)) = 𝔼 y, r y :=
    Fintype.expect_equiv (Equiv.mulRight (f x)) _ _ fun _ => rfl
  have e := Finset.expect_comm Finset.univ Finset.univ (fun y x => r (y * f x))
  simpa [h₁,h₂] using e

omit [NeZero M] in
lemma mod_power {a : G} (ha : a^M = 1) (n : ℕ) : a^(n%M) = a^n := by
  calc
    _ = a^(n%M + M*(n/M)) := by rw [pow_add,pow_mul,ha,one_pow,mul_one]
    _ = a^n := by rw [Nat.mod_add_div]

lemma shifted_power {a : G} (ha : a^M = 1) (t : ZMod M) (n : ℕ) :
    a^(t+n).val = a^t.val * a^n := by
  rw [ZMod.val_add,mod_power ha,pow_add,ZMod.val_natCast,mod_power ha]

lemma Reads.lift_haar {φ : G → ZMod p} (hr : Reads H φ) {a : G} (ha : a ∈ H)
    (he : φ a = 1) (hm : a^M = 1) (hf : Haar hr.rest f) :
    Haar H (fun v : ZMod M × X => a^v.1.val * f v.2) := by
  refine ⟨fun v => mul_mem (H.pow_mem ha _) (hf.1 v.2).1,?_⟩
  intro y hy r
  let n := (φ y).val
  let l (t : ZMod M) := (a^(t+n).val)⁻¹ * (y * a^t.val)
  have hl (t : ZMod M) : l t ∈ hr.rest := by
    refine ⟨mul_mem (inv_mem (pow_mem ha _)) (mul_mem hy (pow_mem ha _)),?_⟩
    unfold l
    rw [shifted_power hm,hr _ (inv_mem (mul_mem (pow_mem ha _) (pow_mem ha _))) _
        (mul_mem hy (pow_mem ha _)),hr.inv (mul_mem (pow_mem ha _) (pow_mem ha _)),
        hr _ (pow_mem ha _) _ (pow_mem ha _),hr _ hy _ (pow_mem ha _),
        hr.pow ha n,he,nsmul_eq_mul,mul_one,show (n:ZMod p) = φ y from ZMod.natCast_zmod_val _]
    abel
  rw [PolynomialSpectrum.prod_real,PolynomialSpectrum.prod_real]
  apply Fintype.expect_equiv (Equiv.addRight (n:ZMod M))
  intro t
  convert hf.2 _ (hl t) (fun z => r (a^(t+n).val * z)) using 1
  apply Finset.expect_congr rfl
  intro x _
  simp [l,mul_assoc]

end NilpotentSystems
