import LayerPacking.Complete
import LayerCriterion.Criterion

/-! Converting primary power tests to integer layer tests, with an additive
bound suitable for summing over different primes. -/
namespace LayerPacking
open BiasCompression Submodule
noncomputable section
universe u
variable {p : ℕ} {X Y Z : Type u} {W : Type*} [AddCommGroup X] [AddCommGroup Y]
  [AddCommGroup Z] [AddCommGroup W]

def size (U : Submodule ℤ X) (V : Submodule ℤ Y) (L : Submodule ℤ Z) :=
  vol X - vol U + (vol Y - vol V) + (vol Z - vol L)

def Packed (T : Tri X Y Z W) (a : ℝ) :=
  ∃ (A : Submodule ℤ X) (B : Submodule ℤ Y) (C : Submodule ℤ Z),
    size A B C ≤ a ∧ LayerCriterion.Layers T A.mkQ B.mkQ C.mkQ

lemma coeff {n : ℕ} (hp : p.Prime) (hX : Primary p X) {U : Submodule ℤ X} {x : X}
    {t : ℕ} (hn : ¬p ∣ n) (h : (p^t*n) • U.mkQ x = 0) : x ∈ depth p t U := by
  obtain ⟨k,hk⟩ := hX x
  have he : addOrderOf (U.mkQ x) ∣ p^k :=
    addOrderOf_dvd_iff_nsmul_eq_zero.mpr (by rw [← map_nsmul,hk,map_zero])
  have hc := ((hp.coprime_iff_not_dvd.mpr hn).pow_left k).of_dvd_left he
  apply (Submodule.Quotient.mk_eq_zero U).mp
  change U.mkQ (p^t • x) = 0
  rw [map_nsmul]
  exact addOrderOf_dvd_iff_nsmul_eq_zero.mp (hc.dvd_of_dvd_mul_right
    (addOrderOf_dvd_iff_nsmul_eq_zero.mpr h))

lemma cod_size (p : ℕ) (U : Submodule ℤ X) (V : Submodule ℤ Y) (L : Submodule ℤ Z) :
    cod p U + cod p V + cod p L = size U V L / Real.log p := by
  rw [cod,cod,cod,←add_div,←add_div,size]


variable {T : Tri X Y Z W} {U : Submodule ℤ X} {V : Submodule ℤ Y} {L : Submodule ℤ Z}
variable [Finite X] [Finite Y] [Finite Z] [Finite W] [IsAddCyclic W]

omit [Finite X] [Finite Y] [Finite Z] [Finite W] [IsAddCyclic W] in
lemma pack_cover (hp : p.Prime) (hX : Primary p X) (hY : Primary p Y)
    (hZ : Primary p Z) {a : ℝ} (h : Cover p T (fun _ => True) a) :
    Packed T (a * Real.log p) := by
  obtain ⟨A,B,C,c,e⟩ := h
  rw [cod_size] at c
  refine ⟨A,B,C,(div_le_iff₀ (lg_pos hp)).mp c,?_⟩
  intro n x y z hx hy hz
  by_cases hn : n = 0
  · simp [hn]
  obtain ⟨t,k,hk,rfl⟩ := Nat.exists_eq_pow_mul_and_not_dvd hn p hp.ne_one
  rw [mul_comm,mul_smul,e t trivial x (coeff hp hX hk hx)
    y (coeff hp hY hk hy) z (coeff hp hZ hk hz),smul_zero]

omit [Finite Y] [Finite Z] [Finite W] [IsAddCyclic W] in
lemma cod_gap (hp : p.Prime) (hX : Primary p X) (U : Submodule ℤ X) (h : cod p U < 1) :
    U = ⊤ := by
  simpa using top_depth_lt hp hX U (n:=0) (by simpa using h)

omit [Finite W] [IsAddCyclic W] in
lemma size_nonneg (U : Submodule ℤ X) (V : Submodule ℤ Y) (L : Submodule ℤ Z) :
    0 ≤ size U V L := by
  have hc : 0 ≤ cod 2 U + cod 2 V + cod 2 L :=
    add_nonneg (add_nonneg (cod_nonneg _) (cod_nonneg _)) (cod_nonneg _)
  rwa [cod_size,le_div_iff₀ (lg_pos Nat.prime_two),zero_mul] at hc

omit [Finite X] [Finite Y] [Finite Z] [Finite W] [IsAddCyclic W] in
lemma Packed.weaken {a b : ℝ} (h : Packed T a) (e : a ≤ b) : Packed T b := by
  obtain ⟨A,B,C,h,t⟩ := h
  exact ⟨A,B,C,h.trans e,t⟩

theorem pack_primary (hp : p.Prime) (hX : Primary p X) (hY : Primary p Y)
    (hZ : Primary p Z) (hz : BoxZero T U V L) (d : ℕ)
    (c : size U V L ≤ (2:ℝ)^(2*d) * Real.log p) :
    Packed T (768 * (2:ℝ)^d * size U V L) := by
  induction d with
  | zero =>
    by_cases h : size U V L < Real.log p
    · have h₁ : cod p U + cod p V + cod p L < 1 := by
        rw [cod_size,div_lt_iff₀ (lg_pos hp),one_mul]; exact h
      have cu := cod_nonneg (p:=p) U
      have cv := cod_nonneg (p:=p) V
      have cl := cod_nonneg (p:=p) L
      have hu := cod_gap hp hX U (by linarith)
      have hv := cod_gap hp hY V (by linarith)
      have hl := cod_gap hp hZ L (by linarith)
      subst U V L
      exact ⟨⊤,⊤,⊤,by simp only [size,vol_top,sub_self,add_zero,mul_zero,le_refl],fun _ x y z _ _ _ => by
        rw [hz x mem_top y mem_top z mem_top,smul_zero]⟩
    · have he : cod p U + cod p V + cod p L ≤ ((2^(2*0):ℕ):ℝ) := by
        rw [cod_size,div_le_iff₀ (lg_pos hp)]
        simpa using c
      apply (pack_cover hp hX hY hZ (packing hp hX hY hZ hz he)).weaken
      simp; linarith [lg_pos hp]
  | succ d ih =>
    by_cases h : size U V L ≤ (2:ℝ)^(2*d)*Real.log p
    · apply (ih h).weaken
      rw [pow_succ];linarith [mul_nonneg (by positivity : (0:ℝ) ≤ 2^d) (size_nonneg U V L)]
    have he : cod p U + cod p V + cod p L ≤ ((2^(2*d.succ):ℕ):ℝ) := by
      rw [cod_size,div_le_iff₀ (lg_pos hp)]
      push_cast
      exact c
    apply (pack_cover hp hX hY hZ (packing hp hX hY hZ hz he)).weaken
    push_cast
    rw [show 2*d.succ = 2*d+2 by omega,pow_add]
    change 192 * ((2:ℝ)^(2*d)*2^2) * 2^(d+1) * Real.log p ≤ _
    linarith [mul_lt_mul_of_pos_right (lt_of_not_ge h) (by positivity : (0:ℝ)<2^(d+1))]

end
end LayerPacking
