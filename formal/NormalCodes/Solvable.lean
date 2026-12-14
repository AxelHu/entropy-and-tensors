import NormalCodes.Split

/-! # Products of subgroups belonging to distinct primes in solvable groups -/
namespace NormalCodes
open Subgroup
variable {G : Type*} [Group G] [Finite G]

lemma has_normal_primary [Nontrivial G] [hs : IsSolvable G] :
    ∃ (p : ℕ) (N : Subgroup G), p.Prime ∧ N.Normal ∧ N ≠ ⊥ ∧ IsPGroup p N := by
  classical
  obtain ⟨hex⟩ := hs
  obtain ⟨m, hm, hbot⟩ : ∃ m, derivedSeries G m ≠ ⊥ ∧ derivedSeries G (m + 1) = ⊥ := by
    have h := Nat.find_spec hex
    cases he : Nat.find hex with
    | zero => exact (top_ne_bot (α := Subgroup G) (by rw [he] at h; exact h)).elim
    | succ m =>
      refine ⟨m, fun h' => ?_, he ▸ h⟩
      have hi := Nat.find_min' hex h'
      rw [he] at hi
      exact Nat.not_succ_le_self m hi
  let A := derivedSeries G m
  have hAA : A ≤ centralizer A :=
    commutator_eq_bot_iff_le_centralizer.mp ((derivedSeries_succ G m).symm.trans hbot)
  obtain ⟨p, hp, hd⟩ := Nat.exists_prime_and_dvd (show Nat.card A ≠ 1 from mt card_eq_one.mp hm)
  haveI : Fact p.Prime := ⟨hp⟩
  let D : Sylow p A := Sylow.nonempty.some
  have hn : (D : Subgroup A).Normal := by
    constructor
    intro x hx y
    have hcomm : y * x = x * y := by
      apply Subtype.ext
      exact mem_centralizer_iff.mp (hAA x.property) y y.property
    rwa [hcomm, mul_inv_cancel_right]
  haveI := D.characteristic_of_normal hn
  haveI : A.Normal := derivedSeries_normal G m
  refine ⟨p, D.map A.subtype, hp, inferInstance, ?_, D.isPGroup'.map _⟩
  rw [Ne, ← card_eq_one, card_map_of_injective A.subtype_injective, card_eq_one]
  exact D.ne_bot_of_dvd_card hd

lemma quotient_card_lt {N : Subgroup G} (hn : N ≠ ⊥) :
    Nat.card (G ⧸ N) < Nat.card G := by
  have h : 1 < Nat.card N := lt_of_le_of_ne Nat.card_pos (Ne.symm (mt card_eq_one.mp hn))
  have h' := Nat.mul_lt_mul_of_pos_left h (show 0 < N.index from Nat.card_pos)
  rwa [mul_one, index_mul_card, index_eq_card] at h'

omit [Finite G] in
private lemma single_missing {ι : Type*} (l : List ι) (hnd : l.Nodup) {x y : ι → G}
    (hp : (l.map x).prod = (l.map y).prod)
    (hu : ∀ i ∈ l, ∀ j ∈ l, x i ≠ y i → x j ≠ y j → i = j) :
    ∀ i ∈ l, x i = y i := by
  induction l with
  | nil => simp
  | cons i l ih =>
    obtain ⟨hi, hl⟩ := List.nodup_cons.mp hnd
    simp only [List.map_cons, List.prod_cons] at hp
    by_cases he : x i = y i
    · rw [he] at hp
      have ht := ih hl (mul_left_cancel hp) (fun j hj k hk =>
        hu j (List.mem_cons_of_mem _ hj) k (List.mem_cons_of_mem _ hk))
      simpa only [List.forall_mem_cons] using And.intro he ht
    · have ht : ∀ j ∈ l, x j = y j := by
        intro j hj
        by_contra h
        exact hi ((hu i List.mem_cons_self j (List.mem_cons_of_mem _ hj) he h).symm ▸ hj)
      rw [List.map_congr_left ht] at hp
      exact (he (mul_right_cancel hp)).elim

/-- Multiplication is injective for any ordered family of subgroups at
pairwise distinct primes in a finite solvable group. -/
lemma ordered_unique {G : Type*} [Group G] [Finite G] {ι : Type*} {p : ι → ℕ} (pr : ∀ i, (p i).Prime)
    (pi : Function.Injective p) (l : List ι) (hnd : l.Nodup)
    [IsSolvable G] (A : ι → Subgroup G) (hA : ∀ i, IsPGroup (p i) (A i))
    (x y : ι → G) (hx : ∀ i, x i ∈ A i) (hy : ∀ i, y i ∈ A i)
    (hxy : (l.map x).prod = (l.map y).prod) : ∀ i ∈ l, x i = y i := by
  by_cases hs : Subsingleton G
  · exact fun i _ => Subsingleton.elim _ _
  haveI : Nontrivial G := not_subsingleton_iff_nontrivial.mp hs
  obtain ⟨q, K, hq, hkn, hK, hpk⟩ := has_normal_primary (G := G)
  let f := QuotientGroup.mk' K
  have hu := ordered_unique (G := G ⧸ K) pr pi l hnd (fun i => (A i).map f)
    (fun i => (hA i).map f) (f ∘ x) (f ∘ y)
    (fun i => ⟨x i, hx i, rfl⟩) (fun i => ⟨y i, hy i, rfl⟩)
    (by rw [List.prod_map_hom, List.prod_map_hom, hxy])
  have hone : ∀ i ∈ l, x i ≠ y i → p i = q := by
    intro i hi hneq
    by_contra hpq
    haveI : Fact q.Prime := ⟨hq⟩
    haveI : Fact (p i).Prime := ⟨pr i⟩
    have hdis := IsPGroup.disjoint_of_ne (p i) q hpq (A i) K (hA i) hpk
    exact hneq (inv_mul_eq_one.mp (Subgroup.disjoint_def.mp hdis
      ((A i).mul_mem ((A i).inv_mem (hx i)) (hy i)) (QuotientGroup.eq.mp (hu i hi))))
  exact single_missing l hnd hxy fun i hi j hj hni hnj =>
    pi ((hone i hi hni).trans (hone j hj hnj).symm)
termination_by Nat.card G
decreasing_by exact quotient_card_lt hK

end NormalCodes
