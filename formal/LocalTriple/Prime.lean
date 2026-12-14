import LocalTriple.Threshold
import LocalTriple.Chain

/-! # The prime-power case of the classification -/
namespace LocalTriple
open Subgroup ClassThree
variable {K : Type*} [Group K] [Finite K] {p : ℕ} [Fact p.Prime]
  (hp : IsPGroup p K) (n : ¬ Wide K)

include hp in
lemma div_index {Y : Subgroup K} (hy : Y ≠ ⊤) : p ∣ Y.index := by
  obtain ⟨d,e⟩ := hp.index Y
  cases d with
  | zero => exact (hy (index_eq_one.mp (by simpa using e))).elim
  | succ d => rw [e,pow_succ]; exact dvd_mul_left _ _

include hp n in
lemma outside {M Z : Subgroup K} (hm : IsCoatom M) (hz : Z ≠ ⊤) (hle : ¬ Z ≤ M) :
    p = 2 ∧ Z.index = 2 ∧ M.index = 2 := by
  haveI := hp.isNilpotent
  haveI : M.Normal := NormalizerCondition.normal_of_coatom M normalizerCondition_of_isNilpotent hm
  have full := hm.lt_iff.mp (show M < Z ⊔ M from
    lt_of_le_of_ne le_sup_right (fun e => hle (le_sup_left.trans e.ge)))
  have e := inter_card Z M
  rw [full,card_top] at e
  exact narrow_prime_power Fact.out (div_index hp hz) (div_index hp hm.1)
    (large_index hz) (large_index hm.1) (narrow n hz hm.1 e)

lemma eq_of_same_index {Y Z : Subgroup K} (h : Y ≤ Z) (e : Y.index = Z.index) : Y = Z := by
  apply eq_of_le_of_card_ge h
  apply le_of_mul_le_mul_left _ (Nat.card_pos (α:=K ⧸ Z))
  change Z.index * Nat.card Z ≤ Z.index * Nat.card Y
  rw [index_mul_card,←e,index_mul_card]

include hp n in
lemma coatom_cyclic (nc : ¬ IsCyclic K) {M : Subgroup K} (hm : IsCoatom M) :
    IsCyclic M := by
  have proper (z : K) : zpowers z ≠ ⊤ :=
    fun eq => nc (isCyclic_iff_exists_zpowers_eq_top.mpr ⟨z,eq⟩)
  obtain ⟨x,_,hx⟩ := Set.not_subset.mp (show ¬ ((⊤ : Subgroup K) : Set K) ⊆ M from
    fun l => hm.1 (top_unique l))
  have mx := outside hp n hm (proper x) (fun l => hx (l (mem_zpowers _)))
  obtain ⟨N,hn,hx'⟩ := (eq_top_or_exists_le_coatom (zpowers x)).resolve_left (proper x)
  have hmn : ¬ M ≤ N := by
    intro l
    rcases hm.le_iff.mp l with e|e
    · exact hn.1 e
    · exact hx ((hx'.trans e.le) (mem_zpowers _))
  obtain ⟨y,hy,hy'⟩ := Set.not_subset.mp (show ¬ (M:Set K) ⊆ N from hmn)
  have sy := outside hp n hn (proper y) (fun l => hy' (l (mem_zpowers _)))
  exact M.isCyclic_iff_exists_zpowers_eq_top.mpr
    ⟨y,eq_of_same_index (zpowers_le_of_mem hy) (sy.2.1.trans mx.2.2.symm)⟩

include hp n in
lemma incomparable {Y Z : Subgroup K} (h : ¬ Y ≤ Z) (h' : ¬ Z ≤ Y) :
    p = 2 ∧ Z.index = 2 := by
  have nc : ¬ IsCyclic K := fun _ => (chain hp Y Z).elim h h'
  have hy : Y ≠ ⊤ := fun e => h' (e.symm ▸ le_top)
  have hz : Z ≠ ⊤ := fun e => h (e.symm ▸ le_top)
  obtain ⟨M,hm,l⟩ := (eq_top_or_exists_le_coatom Y).resolve_left hy
  haveI := coatom_cyclic hp n nc hm
  have z : ¬ Z ≤ M := fun l' => (chain_inside hp l l').elim h h'
  have a := outside hp n hm hz z
  exact ⟨a.1,a.2.1⟩

include hp n in
lemma blocked_prime : Blocked K := by
  right
  intro Y Z
  by_cases h : Y ≤ Z
  · exact .inl h
  by_cases h' : Z ≤ Y
  · exact .inr (.inl h')
  exact .inr (.inr ⟨(incomparable hp n h' h).2,(incomparable hp n h h').2⟩)

end LocalTriple
