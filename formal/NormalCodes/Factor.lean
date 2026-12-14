import NormalCodes.Coordinates
import NormalCodes.SylowBlocks

/-! # Simultaneous Sylow factorisation, including non-solvable groups -/
namespace NormalCodes
open Subgroup

variable {G : Type*} [Group G] [Finite G] {ι : Type*} [Fintype ι] {p : ι → ℕ}

private def assemble {D B A : ι → Type*} (e : ∀ i, D i × B i ≃ A i) :
    (∀ i, D i) × (∀ i, B i) ≃ (∀ i, A i) where
  toFun z i := e i (z.1 i, z.2 i)
  invFun x := (fun i => ((e i).symm (x i)).1, fun i => ((e i).symm (x i)).2)
  left_inv z := by simp
  right_inv x := by simp

private lemma combine {P H : Subgroup G} (s : Split P H)
    (pr : ∀ i, (p i).Prime) (pi : Function.Injective p)
    (cover : (Nat.card G).primeFactors ⊆ Finset.univ.image p)
    {B : ∀ i, Sylow (p i) H} (hc : Coordinates B) :
    ∃ A : ∀ i, Sylow (p i) G, Coordinates A := by
  classical
  choose A hAB using fun i => (B i).exists_comap_subtype_eq
  let D := fun i => Digit H (A i).toSubgroup.subtype
  let AH := fun i => (B i).toSubgroup
  have spl (i : ι) := by
    haveI : Fact (p i).Prime := ⟨pr i⟩
    exact s.primary (A i) (B i) (hAB i)
  choose e he using spl
  let ev := assemble e
  obtain ⟨eG, hG⟩ := s.base
  obtain ⟨eH, hH⟩ := hc
  have hsize : Nat.card (∀ i, D i) = Nat.card (Digit H (MonoidHom.id G)) := by
    apply Nat.mul_right_cancel (show 0 < Nat.card (∀ i, AH i) from Nat.card_pos)
    calc
      _ = Nat.card (∀ i, (A i).toSubgroup) := by
        rw [← Nat.card_prod]; exact Nat.card_congr ev
      _ = Nat.card G := size A pr pi cover
      _ = _ := by rw [← Nat.card_congr eG, Nat.card_prod, Nat.card_congr eH]
  obtain ⟨d⟩ := Finite.card_eq.mp hsize
  refine ⟨A, ev.symm.trans ((Equiv.prodCongr d eH).trans eG), ?_⟩
  intro K hK x y
  obtain ⟨⟨u,x⟩,rfl⟩ := ev.surjective x
  obtain ⟨⟨v,y⟩,rfl⟩ := ev.surjective y
  simp only [Equiv.trans_apply, Equiv.symm_apply_apply, Equiv.prodCongr_apply, Prod.map, hG K hK,
    d.injective.eq_iff]
  have hh : ((eH x : H) : G)⁻¹ * ((eH y : H) : G) ∈ K ↔
      ∀ i, ((x i : H) : G)⁻¹ * ((y i : H) : G) ∈ K :=
    hH (K.subgroupOf H) inferInstance x y
  rw [hh]
  constructor
  · rintro ⟨h,hxy⟩ i
    exact (he i K hK (u i) (v i) (x i) (y i)).mpr
      ⟨h.imp_right fun huv => congrFun huv i, hxy i⟩
  · intro hxy
    have h (i : ι) := (he i K hK (u i) (v i) (x i) (y i)).mp (hxy i)
    refine ⟨?_, fun i => (h i).2⟩
    by_cases hk : P ≤ K
    · exact Or.inl hk
    · exact Or.inr (funext fun i => (h i).1.resolve_left hk)

private theorem factor_aux {F : Type*} [Group F] [Finite F]
    (pr : ∀ i, (p i).Prime) (pi : Function.Injective p)
    (cover : (Nat.card F).primeFactors ⊆ Finset.univ.image p) :
    ∃ A : ∀ i, Sylow (p i) F, Coordinates A := by
  classical
  by_cases h : IsSolvable F
  · exact ⟨_, solvable_coordinates (fun i => Classical.choice Sylow.nonempty) pr pi cover⟩
  obtain ⟨P,H,s⟩ := exists_split h
  have hh := (Nat.primeFactors_mono H.card_subgroup_dvd_card Nat.card_pos.ne').trans cover
  obtain ⟨B,hB⟩ := factor_aux (F := H) pr pi hh
  exact combine s pr pi cover hB
termination_by Nat.card F
decreasing_by
  have hlt := Nat.mul_lt_mul_of_pos_left (Subgroup.one_lt_index_of_ne_top s.proper)
    (show 0 < Nat.card H from Nat.card_pos)
  rwa [mul_one,card_mul_index] at hlt

private lemma transport {q : ℕ} [Fact q.Prime] (A B : Sylow q G) :
    ∃ e : A.toSubgroup ≃ B.toSubgroup, ∀ K : Subgroup G, K.Normal →
      ∀ x y, (e x : G)⁻¹ * (e y : G) ∈ K ↔ (x : G)⁻¹ * (y : G) ∈ K := by
  obtain ⟨g,rfl⟩ := MulAction.exists_smul_eq G A B
  refine ⟨((MulAut.conj g).subgroupMap A.toSubgroup).toEquiv,?_⟩
  intro K hK x y
  have hg : g ∈ normalizer (K : Set G) := by rw [K.normalizer_eq_top]; exact mem_top _
  change ((MulAut.conj g) (x : G))⁻¹ * ((MulAut.conj g) (y : G)) ∈ K ↔ _
  rw [← map_inv, ← map_mul, MulAut.conj_apply]
  exact (mem_normalizer_iff.mp hg _).symm

/-- All normal congruences are simultaneously products of their Sylow
restrictions. The prime list may include extra primes. -/
theorem factor (A : ∀ i, Sylow (p i) G)
    (pr : ∀ i, (p i).Prime) (pi : Function.Injective p)
    (cover : (Nat.card G).primeFactors ⊆ Finset.univ.image p) : Coordinates A := by
  classical
  obtain ⟨B,e,h⟩ := factor_aux (F := G) pr pi cover
  have tr (i : ι) := by
    haveI : Fact (p i).Prime := ⟨pr i⟩
    exact transport (A i) (B i)
  choose d hd using tr
  refine ⟨(Equiv.piCongrRight d).trans e,?_⟩
  intro K hK x y
  rw [Equiv.trans_apply, Equiv.trans_apply, h K hK]
  exact forall_congr' fun i => hd i K hK (x i) (y i)

abbrev Primes (F : Type*) := ↥(Nat.card F).primeFactors

/-- The simultaneous factorisation theorem for any choice of Sylow subgroups. -/
theorem simultaneous (A : ∀ q : Primes G, Sylow q.val G) : Coordinates A := by
  refine factor (p := Subtype.val) A (fun i => Nat.prime_of_mem_primeFactors i.property)
    Subtype.val_injective ?_
  exact fun q hq => Finset.mem_image.mpr ⟨⟨q,hq⟩,Finset.mem_univ _,rfl⟩

end NormalCodes
