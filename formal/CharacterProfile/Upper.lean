import CharacterProfile.Product
import CharacterProfile.Colours
import MatchTPP.Reduction

/-! A nonuniform upper bound for arbitrary TPP subsets. -/
noncomputable section
namespace CharacterProfile
open QuadraticTPP MatchTPP PriceDigits Pairing DigitTPP
open scoped Classical commutatorElement
variable {G I J K : Type*} [Group G] (s : Layer G)

def bracket : Pairing G (Additive s.W) where
  val x y := Additive.ofMul (s.c x y)
  left x y z := by rw [s.cLeft]; rfl
  skew x y := by
    apply Additive.toMul.injective
    exact Subtype.ext (commutatorElement_inv y x).symm

lemma nozero {W : Type*} [Fintype W] [AddCommGroup W] {m : W → ℕ}
    (h : zeroFree id m) : m 0 = 0 := by
  have a := h (fun i => if i = 0 then m 0 else 0)
    (fun i => by dsimp; split; · subst i; exact le_rfl
                 · exact Nat.zero_le _) (by simp [ite_smul]) 0
  simpa using a

theorem upper [Finite G] [Finite I] [Finite J] [Finite K]
    {x : I → G} {y : J → G} {z : K → G} (h : UniqueTriple x y z)
    [Fintype (Additive s.W)] {p n : ℕ} [Fact p.Prime] (hn : 0 < n)
    (ann : ∀ c : Additive s.W, (p^n) • c = 0)
    (Y : Additive s.W → Finset G)
    (separate : ∀ c, c ≠ 0 → c ∉ (bracket s).reach (Y c)) :
    ∃ m : Additive s.W → ℕ, zeroFree id m ∧
      Nat.card I * Nat.card J * Nat.card K ≤ Nat.card G *
        ((p^n)^Fintype.card (Additive s.W) *
          ∏ j, (2 * Fintype.card (Additive s.W)^2 * (Y j).card + p^n)^m j) := by
  obtain ⟨u,v,hc,hv⟩ := (bracket s).coordinate Y separate
  let F := fun i : I × J × K => x i.1 * y i.2.1 * z i.2.2
  obtain ⟨t,ht⟩ := largest F
  rw [Nat.card_prod,Nat.card_prod,← mul_assoc] at ht
  let L := {i // F i = t}
  letI : Fintype L := Fintype.ofFinite L
  let a := fun i : L => x i.val.1
  let b := fun i : L => y i.val.2.1
  let f := fun i : L => z i.val.2.2
  let r : L → Slot Y ⊕ Slot Y → ℕ := fun i => Sum.elim (u (a i)) (u (a i * b i))
  let c : L → Slot Y ⊕ Slot Y → Additive s.W := fun j => Sum.elim (v (a j)⁻¹) (v (b j)⁻¹)
  have eq (i j : L) : dotN _ _ (r i) (c j) =
      Additive.ofMul (score s (a i) (a j) (b i) (b j)) := by
    rw [eval,Fintype.sum_sum_type]
    change dotN _ _ (u (a i)) (v (a j)⁻¹) + dotN _ _ (u (a i * b i)) (v (b j)⁻¹) = _
    rw [hc,hc]; rfl
  have prod (i : L) : a i * b i * f i = (1 : s.W).val * t := by
    rw [Subgroup.coe_one,one_mul]; exact i.property
  have match' : Matching (dotN _ _) r c := by
    intro i j
    refine ⟨fun e => ?_,by rintro rfl; rfl⟩
    rw [eq,eq] at e
    have eh := Additive.ofMul.injective e
    have hf : a i * (a j)⁻¹ * (b i * (b j)⁻¹) * (f i * (f j)⁻¹) = 1 := by
      rw [MatchTPP.shuffle s _ _ _ _ _ _ _ _ (prod i),eh,
        ← MatchTPP.shuffle s _ _ _ _ _ _ _ _ (prod j)]
      simp
    obtain ⟨e₁,e₂,e₃⟩ := h _ _ _ _ _ _ hf
    exact Subtype.ext (Prod.ext e₁ (Prod.ext e₂ e₃))
  let A := fun j => (available Y j).disjSum (available Y j)
  have ok (i : L) (k : Slot Y ⊕ Slot Y) : ∃ j, k ∈ A j ∧ c i k = id j := by
    refine ⟨c i k,?_,rfl⟩
    cases k with
    | inl k => exact Finset.inl_mem_disjSum.mpr (hv _ k)
    | inr k => exact Finset.inr_mem_disjSum.mpr (hv _ k)
  obtain ⟨m,free,bd⟩ := product_bound hn ann A ok match'
  refine ⟨m,free,ht.trans (Nat.mul_le_mul_left _ ?_)⟩
  rw [Nat.card_eq_fintype_card]
  refine bd.trans (Nat.mul_le_mul_left _ (Finset.prod_le_prod' ?_))
  intro j _
  by_cases e : j = 0
  · simp [e,nozero free]
  apply Nat.pow_le_pow_left
  apply Nat.add_le_add_right
  rw [show A j = _ from rfl,Finset.card_disjSum,← two_mul,mul_assoc,sq]
  exact Nat.mul_le_mul_left _ (size Y j e)

end CharacterProfile
