import PriceDigits.Threshold
import MatchTPP.Bound

/-! A palette at a position may depend on its possible commutator values.
The labels are assigned only on a single nonvanishing test column. -/
noncomputable section
namespace CharacterProfile
open MatchTPP PriceDigits
open scoped Classical

variable {J κ W R : Type*} [Fintype J] [AddCommGroup W] [CommRing R]

def flatten (A : J → Finset κ) (s : (j : J) → Multiset (A j)) :=
  ∑ j, (s j).map (fun t => t.val)

theorem colour (A : J → Finset κ) (g : J → W) (δ : Multiplicative W →* R)
    (d : κ → R) (ok : ∀ t, ∃ j, t ∈ A j ∧ d t = inc δ (g j))
    (s : Multiset κ) :
    ∃ m, flatten A m = s ∧ mon d s = prod δ g (fun j => (m j).card) := by
  induction s using Multiset.induction_on with
  | empty => exact ⟨fun _ => 0,by simp [flatten],by simp [mon,prod]⟩
  | @cons t s ih =>
    obtain ⟨j,hj,price⟩ := ok t
    obtain ⟨m,hm,hv⟩ := ih
    let b : (i : J) → Multiset (A i) := Function.update m j (⟨t,hj⟩ ::ₘ m j)
    refine ⟨b,?_,?_⟩
    · have ee (i : J) : (b i).map Subtype.val =
          (if j = i then {t} else 0) + (m i).map Subtype.val := by
        by_cases he : i = j
        · subst i; simp [b]
        · simp [b,he,Ne.symm he]
      simp only [flatten,ee,Finset.sum_add_distrib,Finset.sum_ite_eq,
        Finset.mem_univ,if_true]
      rw [← hm]
      simp [flatten]
    · letI : LinearOrder J := LinearOrder.lift' (Fintype.equivFin J)
        (Fintype.equivFin J).injective
      have eq : (fun i => (b i).card) = bump j 1 + (fun i => (m i).card) := by
        funext i
        by_cases he : i = j
        · subst i; simp [b,bump,add_comm]
        · simp [b,bump,he]
      rw [eq,prod_add,prod_bump,pow_one,← price,← hv]
      simp [mon]

variable {p : ℕ} [Fact p.Prime] {I : Type*} [Fintype I] [Fintype κ]

def enc (p : ℕ) (c : I → κ → W) (t : κ) (i : I) :=
  inc (AddMonoidAlgebra.of (ZMod p) W) (c i t)

omit [Fact p.Prime] [Fintype κ] [Fintype I] in
lemma enc_single (p : ℕ) (c : I → κ → W) (s : Multiset κ) (i : I) :
    mon (enc p c) s i = mon (fun t => enc p c t i) s := by
  induction s using Multiset.induction_on with
  | empty => simp [mon]
  | @cons t s ih =>
    simp only [mon,Multiset.map_cons,Multiset.prod_cons,Pi.mul_apply] at ih ⊢
    rw [ih]

theorem palette (p : ℕ) [Fact p.Prime] (A : J → Finset κ) (g : J → W)
    (P : Finset (J → ℕ)) (test : ∀ a, Survives p g a → a ∈ P)
    {r : I → κ → ℕ} {c : I → κ → W}
    (ok : ∀ i t, ∃ j, t ∈ A j ∧ c i t = g j)
    (h : Matching (dotN κ W) r c) :
    Fintype.card I ≤ ∑ a ∈ P, ∏ j, ((A j).card + a j - 1).choose (a j) := by
  let d := enc p c
  let T := (a : P) × ((j : J) → Sym (A j) (a.val j))
  let M : T → I → Alg p W := fun t => mon d (flatten A (fun j => (t.2 j).toMultiset))
  have sub : Submodule.span (ZMod p) (Set.range (mon d)) ≤
      Submodule.span (ZMod p) (Set.range M) := by
    apply Submodule.span_le.mpr
    rintro _ ⟨s,rfl⟩
    by_cases z : mon d s = 0
    · rw [z]; exact Submodule.zero_mem _
    obtain ⟨i,nz⟩ := Function.ne_iff.mp z
    change mon (enc p c) s i ≠ 0 at nz
    rw [enc_single] at nz
    obtain ⟨m,hm,hp⟩ := colour A g (AddMonoidAlgebra.of (ZMod p) W)
      (fun t => d t i) (fun t => by
        obtain ⟨j,hj,e⟩ := ok i t
        exact ⟨j,hj,by simp only [d,enc,e]⟩) s
    have ha := test (fun j => (m j).card) (by rw [Survives,← hp]; exact nz)
    exact Submodule.subset_span ⟨⟨⟨_,ha⟩,fun j => Sym.mk (m j) rfl⟩,by
      change mon d (flatten A m) = mon d s
      rw [hm]⟩
  let rows : I → I → Alg p W := fun i => ∏ t, (d t + 1)^r i t
  have le : Submodule.span (ZMod p) (Set.range rows) ≤ Submodule.span (ZMod p) (Set.range M) := by
    refine le_trans (Submodule.span_le.mpr ?_) sub
    rintro _ ⟨i,rfl⟩
    exact units_mem (ZMod p) d (r i)
  have ind : LinearIndependent (ZMod p) rows := by
    let δ := AddMonoidAlgebra.of (ZMod p) W
    have e : rows =
        (fun i j => (AddMonoidAlgebra.single (dotN κ W (r i) (c j)) 1 : Alg p W)) := by
      funext i j
      change (∏ t, (d t + 1)^r i t) j = δ (Multiplicative.ofAdd (dotN κ W (r i) (c j)))
      simp only [Finset.prod_apply,Pi.pow_apply,Pi.add_apply,d,enc,inc,Pi.one_apply,δ,
        sub_add_cancel,eval,ofAdd_sum,map_prod,ofAdd_nsmul,map_pow]
    rw [e]
    exact independent _ h
  letI := Module.Finite.span_of_finite (ZMod p) (Set.finite_range M)
  have rle := (finrank_span_eq_card ind).symm.le.trans
    ((Submodule.finrank_mono le).trans (finrank_range_le_card M))
  refine rle.trans_eq ?_
  rw [show Fintype.card T = ∑ a : P, Fintype.card ((j : J) → Sym (A j) (a.val j)) from
    Fintype.card_sigma,← Finset.sum_attach P]
  simp only [Fintype.card_pi,Sym.card_sym_eq_choose,Fintype.card_coe,Finset.attach_eq_univ]

end CharacterProfile
