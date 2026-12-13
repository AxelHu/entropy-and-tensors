import SecretForcing.Bound

/-!
# Mixed-linear competitors, with arbitrary grouping and contraction

The full ground-set profile may belong to a closure of a conic hull,
not just an actual mixture. Quotienting by the common conditioning
subspace realizes the conditional ranks over the same division ring.
-/

namespace SecretForcing
open RankGap
noncomputable section
universe u v w

variable {α : Type w}
variable {K : Type u} {M : Type v} [DivisionRing K] [AddCommGroup M] [Module K M]
variable [FiniteDimensional K M]
local notation "S" => Submodule K M

def spanAt (X : α → S) (T : Set α) : S := ⨆ i ∈ T, X i

omit [FiniteDimensional K M] in
lemma span_union (X : α → S) (T U : Set α) :
    spanAt X (T ∪ U) = spanAt X T ⊔ spanAt X U := by
  apply le_antisymm
  · exact iSup₂_le fun i hi => hi.elim
      (fun h => (le_iSup₂ (f := fun i _ => X i) i h).trans le_sup_left)
      (fun h => (le_iSup₂ (f := fun i _ => X i) i h).trans le_sup_right)
  · exact sup_le (iSup₂_le fun i hi => le_iSup₂ (f := fun i _ => X i) i (Or.inl hi))
      (iSup₂_le fun i hi => le_iSup₂ (f := fun i _ => X i) i (Or.inr hi))

lemma quotient (A B : S) : r (A.map B.mkQ) = r (A ⊔ B) - r B := by
  rw [← loss_sup,loss]
  have h := LinearMap.finrank_range_add_finrank_ker (B.mkQ.domRestrict A)
  rw [LinearMap.range_domRestrict,LinearMap.ker_domRestrict,Submodule.ker_mkQ,
    ← A.finrank_map_subtype_eq,Submodule.map_comap_subtype] at h
  apply eq_sub_of_add_eq
  unfold r
  exact_mod_cast h

def sample (X : α → S) (T : Set α) : ℝ := r (spanAt X T)

inductive Mixture : (Set α → ℝ) → Prop where
  | zero : Mixture 0
  | field {L W : Type*} [DivisionRing L] [AddCommGroup W] [Module L W]
      [FiniteDimensional L W] (X : α → Submodule L W) : Mixture (sample X)
  | add {x y} : Mixture x → Mixture y → Mixture (x + y)
  | smul {x} (c : ℝ) : 0 ≤ c → Mixture x → Mixture (c • x)

def test (g : Point → Set α) (B : Set α) (h : Set α → ℝ) : Profile :=
  fun U => h ((⋃ i ∈ U, g i) ∪ B) - h B

omit [FiniteDimensional K M] in
private lemma collect (X : α → S) (g : Point → Set α) (B : S) (U : Finset Point) :
    (spanAt X (⋃ i ∈ U, g i)).map B.mkQ =
      U.sup (fun i => (spanAt X (g i)).map B.mkQ) := by
  induction U using Finset.induction_on with
  | empty => simp [spanAt]
  | @insert i U hi ih =>
    have t : (⋃ j ∈ insert i U, g j) = g i ∪ (⋃ j ∈ U, g j) := by ext; simp
    rw [t,span_union,Submodule.map_sup,Finset.sup_insert,ih]

lemma test_field (X : α → S) (g : Point → Set α) (B : Set α) :
    test g B (sample X) =
      profile (fun i => (spanAt X (g i)).map (spanAt X B).mkQ) := by
  funext U
  rw [test,sample,sample,span_union,profile, ← collect,quotient]

lemma test_mix (g : Point → Set α) (B : Set α) {h : Set α → ℝ} (hx : Mixture.{w,u,v} h) :
    Mix.{u,v} (test g B h) := by
  induction hx with
  | zero =>
    rw [show test g B 0 = 0 by ext; simp [test]]
    exact Mix.zero
  | field X => rw [test_field]; exact Mix.field (fun i => (spanAt X (g i)).map (spanAt X B).mkQ)
  | @add x y _ _ a b =>
    rw [show test g B (x+y) = test g B x + test g B y by ext; simp [test]; ring]
    exact Mix.add a b
  | @smul x c hc _ a =>
    rw [show test g B (c • x) = c • test g B x by ext; simp [test,mul_sub]]
    exact Mix.smul _ hc a

def Mixed (x : Set α → ℝ) : Prop := x ∈ closure {y | Mixture.{w,u,v} y}

theorem Mixed.closed_test {x : Set α → ℝ} (hx : Mixed.{u,v,w} x)
    (g : Point → Set α) (B : Set α) : test g B x ∈ mixedCone.{u,v} := by
  have hc : Continuous (test g B) := by unfold test; fun_prop
  have h : {y | Mixture.{w,u,v} y} ⊆ (test g B) ⁻¹' {z | Mix.{u,v} z} :=
    fun _ hy => test_mix g B hy
  exact hc.closure_preimage_subset {z | Mix.{u,v} z} (closure_mono h hx)

end
end SecretForcing
