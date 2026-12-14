import DigitTPP.Triple

/-! Sizes of the kernel, quotient and three sets. -/
noncomputable section
namespace DigitTPP
open SemidirectProduct

variable {r q B : ℕ} [NeZero r]

lemma cyc_card (n : ℕ) : Nat.card (Cyc n) = n := Nat.card_zmod n

lemma off_card : Nat.card (Off r) = r-1 := by
  rw [Nat.card_eq_fintype_card]
  have u : Fintype.card (Cyc r) = r := (Nat.card_eq_fintype_card.symm.trans (cyc_card _))
  exact (Fintype.card_subtype_compl (fun t : Cyc r => t = 1)).trans (by simp [u])

theorem count_label : Nat.card (Label r q) = r * (q * (q-2)^(r-1)) := by
  rw [Nat.card_prod,Nat.card_prod,Nat.card_fun,cyc_card,off_card,Nat.card_fin,Nat.card_fin]

lemma wheel_card (h : 1 < B) : Nat.card (Wheel r h) = (B^r-1)*r := by
  rw [Nat.card_congr equivProd,Nat.card_prod,cyc_card,cyc_card]

lemma cyc_isCyclic (n : ℕ) : IsCyclic (Cyc n) := by
  apply isCyclic_multiplicative_iff.mpr
  refine isAddCyclic_iff_exists_zmultiples_eq_top.mpr ⟨1,top_unique fun x _ => ?_⟩
  obtain ⟨a,rfl⟩ := ZMod.intCast_surjective x
  exact ⟨a, by simp⟩

lemma kernel (h : 1 < B) : IsCyclic (rightHom (φ:=rotate r h)).ker := by
  rw [← range_inl_eq_ker_rightHom]
  letI := cyc_isCyclic (width B r)
  exact isCyclic_of_surjective _ (MonoidHom.rangeRestrict_surjective _)

theorem cyclic_packing (hr : 1 < r) (hn : 3 ≤ q) :
    ∃ (G : Type) (_ : Group G) (_ : Finite G) (π : G →* Cyc r) (I : Type) (_ : Finite I)
        (x y z : I → G), Function.Surjective π ∧ IsCyclic π.ker ∧
        Nat.card G = ((q^3)^r-1)*r ∧ Nat.card I = r * (q * (q-2)^(r-1)) ∧ UniqueTriple x y z := by
  have hq : 1 < q^3 := one_lt_pow₀ (by omega) (by decide)
  letI : NeZero (width (q^3) r) := ⟨(width_pos hq).ne'⟩
  exact ⟨Wheel r hq, inferInstance, Finite.of_equiv _ equivProd.symm, rightHom, Label r q, inferInstance,
    put hq X, put hq Y, put hq Z, rightHom_surjective, kernel _, wheel_card _, count_label,
    packing hr hn hq⟩

end DigitTPP
