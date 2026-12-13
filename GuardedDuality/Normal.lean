import GuardedDuality.Formulas
import SecretForcing.Cosets

/-! # Ingleton after conditioning normal quotient observations -/
namespace GuardedDuality
open Point SecretForcing Subgroup
noncomputable section
namespace Normal
variable {G α : Type*} [Group G] [Finite G] {base : ℝ}
    (hb : 1 < base) (U : Subgroup G)

/-- Use all subgroups as ambient sites; this permits the common
observation to appear even when not among the original shares. -/
def allRank := (Coset.rank (id : Subgroup G → Subgroup G) hb).contract {U}

def price {base : ℝ} (K : Subgroup G) : ℝ := Real.logb base K.index

lemma logsum (X Y : Subgroup G) [Y.Normal] :
    price (base := base) X + price (base := base) Y =
      price (base := base) (X ⊔ Y) + price (base := base) (X ⊓ Y) := by
  have h : X.index * Y.index = (X ⊔ Y).index * (X ⊓ Y).index := by
    have p := relIndex_mul_index (show Y ≤ X ⊔ Y from le_sup_right)
    rw [relIndex_sup_right] at p
    rw [← p,inf_comm,← Coset.product]; ring
  have nn (K : Subgroup G) : (K.index:ℝ) ≠ 0 := by
    exact_mod_cast (Coset.ipos K).ne'
  unfold price
  rw [← Real.logb_mul (nn X) (nn Y),← Real.logb_mul (nn _) (nn _),
    ← Nat.cast_mul,← Nat.cast_mul,h]

lemma value (T : Set (Subgroup G)) :
    (allRank hb U).h T = price (base := base) (Coset.ker id T ⊓ U) -
      price (base := base) U := by
  simp only [allRank,Rank.contract,Rank.c,Coset.rank,Coset.join,Coset.single,id,price]

lemma known (X Z : Subgroup G) (h : X ⊓ U ≤ Z) :
    (allRank hb U).c {Z} {X} = 0 := by
  rw [Rank.c,value,value,Coset.join,Coset.single,Coset.single,id,id,
    inf_assoc,inf_eq_right.mpr h,sub_self]

theorem common (f : Point → Subgroup G) [hn : (f e ⊓ U : Subgroup G).Normal] :
    HasCommon (allRank hb U) f := by
  let Z := f d ⊓ U ⊔ f e ⊓ U
  have z : Z ≤ U := sup_le inf_le_right inf_le_right
  refine ⟨{Z},known hb U (f d) Z le_sup_left,known hb U (f e) Z le_sup_right,?_⟩
  simp only [value,Coset.join,Coset.single,id,inf_eq_left.mpr z]
  have h := logsum (base := base) (f d ⊓ U) (f e ⊓ U)
  rw [show f d ⊓ U ⊓ (f e ⊓ U) = (f d ⊓ f e) ⊓ U by
        rw [inf_inf_inf_comm,inf_idem]] at h
  unfold Z
  linarith only [h]

variable (N : α → Subgroup G)

omit [Finite G] in
lemma lift (f : Point → α) (S : Finset Point) :
    Coset.ker id (slots (N ∘ f) S) = Coset.ker N (slots f S) := by
  ext x
  simp [Coset.mem,slots]

theorem conditioned (hn : ∀ i, (N i).Normal) (E : Set α) (f : Point → α) :
    0 ≤ ingleton (profile ((Coset.rank N hb).contract E) f) := by
  let V := Coset.ker N E
  haveI : ((N ∘ f) e ⊓ V : Subgroup G).Normal := by
    constructor
    intro a ha b
    refine ⟨(hn (f e)).conj_mem a ha.1 b,(Coset.mem N E).mpr ?_⟩
    intro i hi
    exact (hn i).conj_mem a ((Coset.mem N E).mp ha.2 i hi) b
  have eq : profile ((Coset.rank N hb).contract E) f =
      profile (allRank hb V) (N ∘ f) := by
    funext S
    unfold profile
    rw [value,lift]
    simp only [Rank.contract,Rank.c,Coset.rank,Coset.join,price,V]
  rw [eq]
  exact (common hb V (N ∘ f)).nonnegative

end Normal
end
end GuardedDuality
