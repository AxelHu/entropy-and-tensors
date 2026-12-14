import GroupCompression.Third

/-! Use the three subgroups lemma inside a character kernel to pay for an index. -/
noncomputable section
namespace GroupCompression
open Subgroup QuotientGroup
open scoped commutatorElement
variable {G : Type*} [Group G]

lemma rotate {K M : Subgroup G} [M.Normal] (h : ⁅commutator G,K⁆ ≤ M) :
    ⁅⁅K,K⁆,⊤⁆ ≤ M := by
  let q₀ := mk' M
  have he (X : Subgroup G) : X ≤ M ↔ X.map q₀ = ⊥ := by
    rw [Subgroup.map_eq_bot_iff,show q₀.ker = M from ker_mk' M]
  have ha : ⁅⁅K,⊤⁆,K⁆ ≤ M := (commutator_mono (commutator_mono le_top le_rfl) le_rfl).trans h
  rw [he, map_commutator,map_commutator] at ha ⊢
  apply commutator_commutator_eq_bot_of_rotate ha
  rwa [commutator_comm ((⊤ : Subgroup G).map q₀) (K.map q₀)]

def evDual (f : commutator G →* G →* Scalar) : G →* f.range →* Scalar :=
  { toFun := fun z => (MonoidHom.eval z).comp f.range.subtype
    map_one' := by ext a; simp
    map_mul' := by intros; ext a; simp }

lemma eval_zero (f : commutator G →* G →* Scalar) {z : G} (h : z ∈ (evDual f).ker)
    (x : commutator G) : f x z = 1 :=
  DFunLike.congr_fun (MonoidHom.mem_ker.mp h) (⟨f x,⟨x,rfl⟩⟩ : f.range)

lemma eval_price [Finite G] (f : commutator G →* G →* Scalar) :
    len G - len (evDual f).ker ≤ len (commutator G) - len f.ker := by
  haveI : Finite f.range := Finite.of_surjective _ f.rangeRestrict_surjective
  haveI : Finite (evDual f).range :=
    Finite.of_surjective _ (evDual f).rangeRestrict_surjective
  let e := (CommGroup.monoidHom_mulEquiv_of_hasEnoughRootsOfUnity
    f.range (AlgebraicClosure ℚ)).some
  have hc : Nat.card (evDual f).range ≤ Nat.card f.range :=
    Nat.card_le_card_of_injective (fun a : (evDual f).range => e a.val)
      (e.injective.comp Subtype.val_injective)
  have h : len (evDual f).range ≤ len f.range :=
    Real.log_le_log (pos _) (by exact_mod_cast hc)
  linarith [len_split f,len_split (evDual f)]

lemma derived_killed (φ : center (Q G) →* Scalar) :
    let f := thirdPair φ
    let K := (evDual f).ker
    ⁅K,K⁆ ≤ f.ker.map (commutator G).subtype := by
  intro f K
  have h : ⁅commutator G,K⁆ ≤ hole φ := by
    apply commutator_le.mpr
    intro x hx y hy
    exact (mem_hole φ ⟨x,hx⟩ y).mpr (eval_zero f hy ⟨x,hx⟩)
  intro x hx
  let a : commutator G := ⟨x,commutator_mono (le_top (a := K)) le_top hx⟩
  refine ⟨a,MonoidHom.mem_ker.mpr ?_,rfl⟩
  apply MonoidHom.ext
  intro y
  exact (mem_hole φ a y).mp (commutator_le.mp (rotate h) x hx y (mem_top _))

lemma pay_once [Finite G] [Group.IsNilpotent G] (h : lowerCentralSeries G 2 ≠ ⊥) :
    ∃ K : Subgroup G, Nat.card K < Nat.card G ∧
      len G - len K + len (commutator K) ≤ len (commutator G) := by
  obtain ⟨x,y,he⟩ := third_sep h
  have hv : thirdVal x y ≠ 1 := fun hu => he (congrArg Subtype.val hu)
  obtain ⟨φ,hφ⟩ := CommGroup.exists_apply_ne_one_of_hasEnoughRootsOfUnity
    (center (Q G)) (AlgebraicClosure ℚ) hv
  let f := thirdPair φ
  let K := (evDual f).ker
  refine ⟨K,lt_of_le_of_ne (Nat.le_of_dvd Nat.card_pos K.card_subgroup_dvd_card) ?_,?_⟩
  · intro e
    have hy : y ∈ K := K.eq_top_of_card_eq e ▸ mem_top y
    exact hφ (eval_zero f hy x)
  · have hd : ⁅K,K⁆ ≤ f.ker.map (commutator G).subtype := derived_killed φ
    rw [← map_subtype_commutator] at hd
    have hk := len_le hd
    rw [len_map _ K.subtype_injective,len_map _ (commutator G).subtype_injective] at hk
    have hc : len G - len K ≤ len (commutator G) - len f.ker := eval_price f
    linarith

end GroupCompression
