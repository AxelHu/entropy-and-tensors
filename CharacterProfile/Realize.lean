import CharacterProfile.Probe
import Mathlib.Data.Fintype.Prod
import Mathlib.Algebra.Group.Subgroup.ZPowers.Basic
import Mathlib.Data.Fintype.Order
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-! A commutator value surviving enough probes is realized by a single
pair, even after arbitrary prescribed orthogonality constraints. -/
noncomputable section
namespace CharacterProfile.Pairing
open Finset
open scoped Classical
variable {G W : Type*} [Group G] [AddCommGroup W] [Fintype W]
variable (b : Pairing G W)

lemma enlarge (S : Finset G) :
    ∃ T : Finset G, T.card ≤ (Fintype.card W + 1) * S.card ∧ b.reach T ≤ b.inside S := by
  letI : LinearOrder S := LinearOrder.lift' (Fintype.equivFin S) (Fintype.equivFin S).injective
  let f : S → G := Subtype.val
  let T := univ.image (fun i : W × S => b.rep f i.2 i.1)
  refine ⟨T ∪ S,?_,?_⟩
  · rw [add_mul,one_mul]
    exact (card_union_le T S).trans (Nat.add_le_add_right (card_image_le.trans (by simp)) _)
  · refine (AddSubgroup.closure_le _).mpr ?_
    rintro _ ⟨x,y,hx,rfl⟩
    obtain ⟨z,u,hz,eq⟩ := b.expand f univ (by simp) y
    have hv (i : S) (_ : i ∈ univ) : b.val (b.rep f i (u i)) x = 0 := by
      rw [b.skew,hx _ (mem_union_left S (mem_image.mpr ⟨(u i,i),mem_univ _,rfl⟩)),neg_zero]
    have h : b.val x y = b.val x z := by
      rw [b.skew x y,eq,sum_eq_zero hv,zero_add,← b.skew]
    rw [h]
    exact AddSubgroup.subset_closure ⟨x,z,fun t ht => hx t (mem_union_right _ ht),
      fun t ht => hz ⟨t,ht⟩ (mem_univ _),rfl⟩

def persistent (c : W) (n : ℕ) := ∀ S : Finset G, S.card ≤ n → c ∈ b.reach S

lemma grow (c : W) (L : AddSubgroup W) (hc : c ∉ L) :
    Fintype.card L < Fintype.card ↥(L ⊔ AddSubgroup.zmultiples c) := by
  let f : L → ↥(L ⊔ AddSubgroup.zmultiples c) := fun x => ⟨x.val,(show L ≤ L ⊔ AddSubgroup.zmultiples c from le_sup_left) x.property⟩
  refine Fintype.card_lt_of_injective_of_notMem f
    (fun _ _ h => Subtype.ext (congrArg (fun t : ↥(L ⊔ AddSubgroup.zmultiples c) => t.val) h))
    (b := ⟨c,(show AddSubgroup.zmultiples c ≤ L ⊔ AddSubgroup.zmultiples c from le_sup_right) (AddSubgroup.mem_zmultiples c)⟩) ?_
  rintro ⟨x,hx⟩
  have e : x.val = c := congrArg Subtype.val hx
  exact hc (e ▸ x.property)

variable {b}
lemma combine {c : W} {n : ℕ} (budget : b.persistent c n)
    (k : ℕ) (S : Finset G) (L : AddSubgroup W) (dim : Fintype.card W ≤ k + Fintype.card L)
    (cost : (Fintype.card W + 1) * (S.card + 2*k) ≤ n) :
    ∃ x y, b.quiet S x ∧ b.quiet S y ∧ c - b.val x y ∈ L := by
  induction k generalizing S L with
  | zero =>
    have top : ∀ w : W, w ∈ L := by
      intro w
      by_contra hw
      have := Fintype.card_lt_of_injective_of_notMem (Subtype.val : L → W)
        Subtype.val_injective (b:=w) (by rintro ⟨x,rfl⟩;exact hw x.property)
      omega
    exact ⟨1,1,fun _ _ => b.one _,fun _ _ => b.one _,top _⟩
  | succ k ih =>
    by_cases hc : c ∈ L
    · exact ⟨1,1,fun _ _ => b.one _,fun _ _ => b.one _,by simpa using hc⟩
    have ci : c ∈ b.inside S := by
      obtain ⟨T,hT,sub⟩ := b.enlarge S
      exact sub (budget T (hT.trans
        ((Nat.mul_le_mul_left _ (Nat.le_add_right _ _)).trans cost)))
    have new : ∃ x y, b.quiet S x ∧ b.quiet S y ∧ b.val x y ∉ L := by
      by_contra! h
      apply hc
      exact (AddSubgroup.closure_le L).mpr (by
        rintro _ ⟨x,y,hx,hy,rfl⟩
        exact h _ _ hx hy) ci
    obtain ⟨x,y,hx,hy,nl⟩ := new
    have cost' : (Fintype.card W + 1) * ((insert x (insert y S)).card + 2*k) ≤ n := by
      refine le_trans (Nat.mul_le_mul_left _ ?_) cost
      have a := card_insert_le x (insert y S)
      have d := card_insert_le y S
      omega
    have g := grow _ L nl
    obtain ⟨u,v,hu,hv,hl⟩ := ih (insert x (insert y S))
      (L ⊔ AddSubgroup.zmultiples (b.val x y)) (by omega) cost'
    obtain ⟨w,hw,t,ht,et⟩ := AddSubgroup.mem_sup.mp hl
    obtain ⟨m,rfl⟩ := AddSubgroup.mem_zmultiples_iff.mp ht
    refine ⟨x^m*u,y*v,fun z hz => ?_,fun z hz => ?_,?_⟩
    · rw [b.left,b.power,hx _ hz,hu _ (by simp [hz]),zsmul_zero,zero_add]
    · rw [b.left,hy _ hz,hv _ (by simp [hz]),zero_add]
    have hvx := hv x (by simp)
    have huy := hu y (by simp)
    rw [b.left,b.right,b.power,b.power,b.skew x v,hvx,b.right,huy,neg_zero,zsmul_zero,
      add_zero,zero_add,← sub_sub,sub_right_comm,← et,add_sub_cancel_right]
    exact hw

theorem realize {c : W} {n : ℕ} (budget : b.persistent c n) (S : Finset G)
    (cost : (Fintype.card W + 1) * (S.card + 2*Fintype.card W) ≤ n) :
    ∃ x y, b.quiet S x ∧ b.quiet S y ∧ b.val x y = c := by
  obtain ⟨x,y,hx,hy,eq⟩ := combine budget (Fintype.card W) S ⊥ (Nat.le_add_right _ _) cost
  exact ⟨x,y,hx,hy,(sub_eq_zero.mp (AddSubgroup.mem_bot.mp eq)).symm⟩

end CharacterProfile.Pairing
