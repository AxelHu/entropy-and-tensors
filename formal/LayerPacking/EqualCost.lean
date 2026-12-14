import LayerPacking.Expansion

/-! Exact, not just asymptotic: a weighted expansion and a simultaneous
integer layer cover have the same feasible budgets. -/
namespace LayerPacking
open BiasCompression Submodule
noncomputable section
universe u
variable {p : ℕ} {X Y Z : Type u} {W : Type*} [AddCommGroup X] [AddCommGroup Y]
  [AddCommGroup Z] [AddCommGroup W]

variable {M : Type*} [AddCommGroup M] {d : ℕ}

lemma scalar_eval (r : Row d X M) {x : X} {n : ℕ} (e : n • x ∈ r.coeff.ker) :
    n • r.eval x = 0 := by
  haveI : NeZero r.q := ⟨by have := r.prime.one_lt;omega⟩
  have hr : r.q • r.value = 0 := addOrderOf_dvd_iff_nsmul_eq_zero.mp r.ord.dvd
  have h : n • r.coeff x = 0 := by rw [←map_nsmul];exact e
  rw [Row.eval,← sectionOf_nat _ hr,ZMod.natCast_zmod_val,←map_nsmul,h,map_zero]

lemma read [Finite X] (l : List (Row d X M)) :
    ∃ U : Submodule ℤ X, vol X - vol U ≤ bill l ∧
      ∀ n : ℕ, ∀ x : X, n • x ∈ U → n • expand l x = 0 := by
  induction l with
  | nil => exact ⟨⊤,by rw [vol_top];simp [bill],by simp [expand]⟩
  | cons r l ih =>
    obtain ⟨U,c,e⟩ := ih
    haveI : NeZero r.q := ⟨by have := r.prime.one_lt;omega⟩
    refine ⟨r.coeff.ker ⊓ U,?_,?_⟩
    · have h₁ : vol r.coeff.range ≤ Real.log r.q := by
        have h : vol r.coeff.range ≤ vol (ZMod r.q) := below _
        rwa [show vol (ZMod r.q) = Real.log r.q by rw [vol,Nat.card_zmod]] at h
      change _ ≤ Real.log r.q + bill l
      linarith [modulus r.coeff.ker U,below (r.coeff.ker ⊔ U),BiasCompression.split r.coeff]
    · intro n x hx
      change n • (r.eval x + expand l x) = 0
      rw [smul_add,scalar_eval r hx.1,e _ _ hx.2,zero_add]

variable [Finite X] [Finite Y] [Finite Z] {T : Tri X Y Z W} {a : ℝ}

theorem equal_cost : Paid T a ↔ Packed T a := by
  refine ⟨?_,pay⟩
  rintro ⟨l,m,n,c,e⟩
  obtain ⟨A,ca,ea⟩ := read l
  obtain ⟨B,cb,eb⟩ := read m
  obtain ⟨C,cc,ec⟩ := read n
  refine ⟨A,B,C,(add_le_add (add_le_add ca cb) cc).trans c,?_⟩
  intro k x y z hx hy hz
  have h₁ : k • expand l x y z = 0 :=
    LinearMap.congr_fun (LinearMap.congr_fun (ea k x ((qtest A).mp hx)) y) z
  have h₂ : k • expand m y z x = 0 :=
    LinearMap.congr_fun (LinearMap.congr_fun (eb k y ((qtest B).mp hy)) z) x
  have h₃ : k • expand n z x y = 0 :=
    LinearMap.congr_fun (LinearMap.congr_fun (ec k z ((qtest C).mp hz)) x) y
  rw [e,smul_add,smul_add,h₁,h₂,h₃,zero_add,zero_add]

theorem box_of_paid (h : Paid T a) :
    ∃ (U : Submodule ℤ X) (V : Submodule ℤ Y) (L : Submodule ℤ Z),
      size U V L ≤ a ∧ BoxZero T U V L := by
  obtain ⟨U,V,L,c,e⟩ := equal_cost.mp h
  refine ⟨U,V,L,c,?_⟩
  intro x hx y hy z hz
  simpa only [one_smul] using e 1 x y z ((qtest U).mpr (by rwa [one_smul]))
    ((qtest V).mpr (by rwa [one_smul])) ((qtest L).mpr (by rwa [one_smul]))

#print axioms equal_cost
#print axioms box_of_paid

end
end LayerPacking
