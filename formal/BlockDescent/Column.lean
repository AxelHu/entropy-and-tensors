import BlockDescent.Rectangle
import BlockDescent.Union

/-! A random column interrogates a tuple modulo the winning rectangle. -/
namespace BlockDescent
open Submodule Function Finset
noncomputable section
variable {X Y H C : Type*} [AddCommGroup X] [AddCommGroup Y]
    [AddCommGroup H] [AddCommGroup C] {p q : ℕ}


variable {n : ℕ}

def column (φ : Pencil H X Y C) (T : Submodule ℤ Y) (x : Fin n → X) :
    (Fin n → H) →ₗ[ℤ] T →ₗ[ℤ] C where
  toFun h := ∑ i, (φ (h i) (x i)).domRestrict T
  map_add' h h' := by ext y; simp [sum_add_distrib]
  map_smul' a h := by ext y; simp [Finset.smul_sum]

@[simp] lemma column_apply (φ : Pencil H X Y C) (T : Submodule ℤ Y) (x : Fin n → X)
    (h : Fin n → H) (y : T) : column φ T x h y = ∑ i, φ (h i) (x i) y.val := by
  simp [column]

def readout (M : Submodule ℤ (X →ₗ[ℤ] C)) : X →ₗ[ℤ] M →ₗ[ℤ] C :=
  M.subtype.flip

lemma column_one (φ : Pencil H X Y C) (T : Submodule ℤ Y) (x : Fin n → X)
    (h : H) (i : Fin n) : (φ h (x i)).domRestrict T ∈ (column φ T x).range := by
  refine ⟨fun j => if j = i then h else 0,?_⟩
  ext y
  rw [column_apply,Finset.sum_eq_single i]
  · simp
  · intro j _ hji
    simp [hji]
  · simp

def grow (S : Submodule ℤ X) (x : Fin n → X) : Submodule ℤ X :=
  S ⊔ span ℤ (Set.range x)

lemma extend {φ : Pencil H X Y C} {S : Submodule ℤ X} {T : Submodule ℤ Y}
    (z : ZeroOn φ S T) (x : Fin n → X) :
    ZeroOn φ (grow S x) ((readout (column φ T x).range).ker.map T.subtype) := by
  rintro h u hu _ ⟨y,hy,rfl⟩
  have hle : grow S x ≤ ((φ h).flip y.val).ker := by
    refine sup_le (fun m hm => z h m hm y y.property) (Submodule.span_le.mpr ?_)
    rintro _ ⟨i,rfl⟩
    exact LinearMap.congr_fun (LinearMap.mem_ker.mp hy) ⟨_,column_one φ T x h i⟩
  exact hle hu

lemma grow_map (S : Submodule ℤ X) (x : Fin n → X) :
    (grow S x).map S.mkQ = span ℤ (Set.range (fun i => S.mkQ (x i))) := by
  rw [grow, Submodule.map_sup, Submodule.map_span,← Set.range_comp]
  have h : S.map S.mkQ = ⊥ := by
    apply le_bot_iff.mp
    rintro _ ⟨v,hv,rfl⟩
    exact (show S.mkQ v = 0 by simpa using hv)
  rw [h,sup_eq_right.mpr bot_le]
  rfl

lemma card_cut [Finite X] {L S : Submodule ℤ X} (h : S ≤ L) :
    Nat.card L = Nat.card S * Nat.card (L.map S.mkQ) := by
  have e := card_linear (S.mkQ.domRestrict L)
  erw [LinearMap.ker_domRestrict L S.mkQ,Submodule.ker_mkQ,LinearMap.range_domRestrict L S.mkQ,
      Nat.card_congr (Submodule.comapSubtypeEquivOfLe h).toEquiv] at e
  exact e

lemma card_emb (T : Submodule ℤ Y) (R : Submodule ℤ T) :
    Nat.card (R.map T.subtype) = Nat.card R := by
  exact (Nat.card_congr (Submodule.equivMapOfInjective T.subtype
    (Submodule.injective_subtype _) R).toEquiv).symm

lemma readout_bound [Finite X] [Finite C] [IsAddCyclic C] (M : Submodule ℤ (X →ₗ[ℤ] C)) :
    Nat.card X ≤ Nat.card (readout M).ker * Nat.card M := by
  haveI := BiasCompression.hom_finite X C
  haveI := BiasCompression.hom_finite M C
  rw [card_linear (readout M)]
  exact Nat.mul_le_mul_left _ ((Nat.card_le_card_of_injective
    _ (Submodule.injective_subtype _)).trans (BiasCompression.dual_size M C))

end
end BlockDescent
