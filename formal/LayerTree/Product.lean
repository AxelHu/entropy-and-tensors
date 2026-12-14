import LayerTree.March

/-! A shared label through coprime gluing, with varying numbers of slots. -/
namespace LayerTree
open LayerPacking Submodule Function TwinFiltration.Tensor LayerCriterion BiasCompression Filter
noncomputable section
universe w j v
variable {A : Type v} [AddCommGroup A] {p n k : ℕ} {H : Submodule ℤ A}

variable {a b : ℕ}

lemma common_join [Finite A] (co : a.Coprime b) (kill : Kills A (a*b))
    (ha : Common.{w,j} (LayerPacking.inside H a) k)
    (hb : Common.{w,j} (LayerPacking.inside H b) k) :
    Common.{w,j} H k := by
  obtain ⟨I,Iu,Ic,Ie⟩ := ha
  obtain ⟨J,Ju,Jc,Je⟩ := hb
  let K := I.comap (projection kill) ⊓ J.comap (projection kill.flip)
  refine ⟨K,?_,?_,?_⟩
  · intro z hz
    have h₁ : b • z ∈ H := Iu hz.1
    have h₂ : a • z ∈ H := Ju hz.2
    exact (Submodule.Quotient.mk_eq_zero _).mp (common_zero co.symm
      ((qtest H).mpr h₁) ((qtest H).mpr h₂))
  · refine (combine_vol _ _ I J).trans ((add_le_add Ic Jc).trans ?_)
    rw [←mul_add]
    exact mul_le_mul_of_nonneg_left (torsion_size co kill H) (factor_pos k)
  intro ι _ l W _ T hz r x hx
  exact common_zero (co.symm.pow (Fintype.card ι) (Fintype.card ι))
    (on_piece hz (fun _ => kill) (Ie l) r (fun i => (hx i).1))
    (on_piece hz (fun _ => kill.flip) (Je l) r (fun i => (hx i).2))

theorem common_finite (n : ℕ) (hn : 0 < n) :
    ∀ {A : Type v} [AddCommGroup A] [Finite A] {H : Submodule ℤ A},
      Kills A n → Slim H → Common.{w,j} H k := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro A _ _ H m c
    by_cases h : n = 1
    · subst n
      exact march Nat.prime_two (primary_trivial m) c
    obtain ⟨p,hp,hd⟩ := Nat.exists_prime_and_dvd h
    obtain ⟨r,b,hb,eq⟩ := Nat.exists_eq_pow_mul_and_not_dvd hn.ne' p hp.ne_one
    have hr : r ≠ 0 := by
      intro e;apply hb;simpa [e,eq] using hd
    have h₁ : 0 < b := Nat.pos_of_ne_zero (fun h₀ => hn.ne' (by rw [eq,h₀,mul_zero]))
    have h₂ : b < n := by
      rw [eq]
      simpa only [one_mul] using Nat.mul_lt_mul_of_pos_right (Nat.one_lt_pow hr hp.one_lt) h₁
    have co := (hp.coprime_iff_not_dvd.mpr hb).pow_left r
    rw [eq] at m
    exact common_join co m
      (march hp (primary_tors A p r) (c.pull (tors A (p^r)).subtype))
      (ih b h₂ h₁ (killed_tors A b) (c.pull (tors A b).subtype))

end
end LayerTree
