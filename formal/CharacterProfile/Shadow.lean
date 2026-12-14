import CharacterProfile.Probe
import Mathlib.Analysis.Fourier.FiniteAbelian.PontryaginDuality
import Mathlib.GroupTheory.QuotientGroup.Basic

/-! A two-sided exponential comparison with ordinary central characters.
The shadow counts distinct rows of a scalar bicharacter. -/
noncomputable section
namespace CharacterProfile.Pairing
open Finset
open scoped Classical

variable {G W : Type*} [Group G] [AddCommGroup W]
variable (b : Pairing G W) (ψ : AddChar W ℂ)
def row (x y : G) := ψ (b.val x y)
def shadow := Nat.card (Set.range (b.row ψ))

variable {b ψ}
lemma extendRows [Finite W] (c : W) (det : ψ c ≠ 1) (d : ℕ)
    (deep : ∀ T : Finset G, T.card < d → c ∈ b.reach T) (n : ℕ) (hn : n ≤ d) :
    ∃ T E : Finset G, T.card ≤ n ∧ 2^n ≤ E.card ∧
      ∀ x ∈ E, ∀ z ∈ E, (∀ y ∈ T, b.row ψ x y = b.row ψ z y) → x = z := by
  induction n with
  | zero => exact ⟨∅,{1},by simp⟩
  | succ n ih =>
    obtain ⟨T,E,hT,hE,inj⟩ := ih (by omega)
    have exists_pair : ∃ a y, b.quiet T a ∧ ψ (b.val a y) ≠ 1 := by
      by_contra! h
      let H : AddSubgroup W := {
        carrier := {w | ψ w = 1}
        zero_mem' := ψ.map_zero_eq_one
        add_mem' := fun {x y} hx hy => by
          change ψ x = 1 at hx
          change ψ y = 1 at hy
          change ψ (x+y) = 1
          rw [ψ.map_add_eq_mul,hx,hy,one_mul]
        neg_mem' := fun {x} hx => by
          change ψ x = 1 at hx
          change ψ (-x) = 1
          rw [ψ.map_neg_eq_inv,hx,inv_one] }
      have sub : b.reach T ≤ H := by
        refine (AddSubgroup.closure_le _).mpr ?_
        rintro _ ⟨a,y,hq,rfl⟩
        exact h a y hq
      exact det (sub (deep T (by omega)))
    obtain ⟨a,y,hq,nz⟩ := exists_pair
    have same (x t : G) (ht : t ∈ T) : b.row ψ (a*x) t = b.row ψ x t := by
      rw [row,b.left,hq _ ht,zero_add,row]
    have sep (x : G) : b.row ψ (a*x) y ≠ b.row ψ x y := by
      have nx : ψ (b.val x y) ≠ 0 := by
        intro e;have t := ψ.norm_apply (b.val x y);rw [e,norm_zero] at t;exact zero_ne_one t
      rw [row,b.left,ψ.map_add_eq_mul,row]
      exact fun e => nz (mul_right_cancel₀ nx (e.trans (one_mul _).symm))
    have dis : Disjoint E (E.image (a*·)) := by
      rw [disjoint_left]
      rintro _ he hi
      obtain ⟨x,hx,rfl⟩ := mem_image.mp hi
      exact sep x (congrArg (fun u => b.row ψ u y) (inj _ he _ hx (same x)))
    refine ⟨insert y T,E ∪ E.image (a*·),(card_insert_le _ _).trans (by omega),?_,?_⟩
    · rw [card_union_of_disjoint dis,card_image_of_injective _ (mul_right_injective a),pow_succ]
      omega
    intro x hx z hz ee
    have old (t : G) (ht : t ∈ T) := ee _ (mem_insert_of_mem ht)
    have new := ee y (mem_insert_self _ _)
    rcases mem_union.mp hx with e|e <;> rcases mem_union.mp hz with g|g
    · exact inj _ e _ g old
    · obtain ⟨u,hu,rfl⟩ := mem_image.mp g
      obtain rfl := inj _ e _ hu (fun t ht => (old t ht).trans (same u t ht))
      exact (sep _ new.symm).elim
    · obtain ⟨u,hu,rfl⟩ := mem_image.mp e
      obtain rfl := inj _ hu _ g (fun t ht => (same u t ht).symm.trans (old t ht))
      exact (sep _ new).elim
    · obtain ⟨u,hu,rfl⟩ := mem_image.mp e
      obtain ⟨v,hv,rfl⟩ := mem_image.mp g
      exact congrArg (a*·) (inj _ hu _ hv
        (fun t ht => (same u t ht).symm.trans ((old t ht).trans (same v t ht))))

theorem shadowLower [Finite G] [Finite W] (c : W) (det : ψ c ≠ 1) (d : ℕ)
    (deep : ∀ T : Finset G, T.card < d → c ∈ b.reach T) :
    2^d ≤ b.shadow ψ := by
  obtain ⟨T,E,_,bd,h⟩ := extendRows c det d deep d le_rfl
  let f (x : E) : Set.range (b.row ψ) := ⟨_,⟨x.val,rfl⟩⟩
  have inj : Function.Injective f := fun x z e => Subtype.ext
    (h _ x.property _ z.property (fun t _ => congrFun (congrArg Subtype.val e) t))
  have hE : Nat.card E = E.card := by simp
  exact bd.trans (hE.symm.le.trans (Nat.card_le_card_of_injective f inj))

theorem shadowUpper [Finite W] (c : W) (T : Finset G) (nc : c ∉ b.reach T) :
    ∃ χ : AddChar W ℂ, χ c ≠ 1 ∧ b.shadow χ ≤ Nat.card W ^ T.card := by
  let H := b.reach T
  let q := QuotientAddGroup.mk' H
  have nz : q c ≠ 0 := fun h => nc (QuotientAddGroup.eq_zero_iff _ |>.mp h)
  obtain ⟨φ,nφ⟩ := AddChar.exists_apply_ne_zero.mpr nz
  let χ := φ.compAddMonoidHom q
  refine ⟨χ,nφ,?_⟩
  let R := Set.range (b.row χ)
  let e : R → G := fun r => r.property.choose
  let f : R → T → W := fun r t => b.val (e r) t.val
  have inj : Function.Injective f := by
    intro r s he
    have quiet : b.quiet T ((e r)⁻¹ * e s) := by
      intro t ht
      rw [b.left,b.inv,← show b.val (e r) t = b.val (e s) t from congrFun he ⟨t,ht⟩,neg_add_cancel]
    apply Subtype.ext
    rw [← r.property.choose_spec,← s.property.choose_spec]
    funext z
    have inH : b.val ((e r)⁻¹ * e s) z ∈ H :=
      AddSubgroup.subset_closure ⟨_,_,quiet,rfl⟩
    have hz : q (b.val ((e r)⁻¹ * e s) z) = 0 := (QuotientAddGroup.eq_zero_iff _).mpr inH
    rw [b.left,b.inv,map_add,map_neg,neg_add_eq_zero] at hz
    exact congrArg φ hz
  have hT : Nat.card T = T.card := by simp
  simpa only [Nat.card_fun,hT] using Nat.card_le_card_of_injective f inj

end CharacterProfile.Pairing
