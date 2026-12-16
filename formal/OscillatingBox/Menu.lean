import OscillatingBox.Digits

/-! Finite menus: retain all suffix labels but only C-labels in the prefix. -/
noncomputable section
namespace OscillatingBox
open Finset Metric Filter Topology
open scoped Classical NNReal ENNReal

def choices (full : Bool) : Bool → Finset Letter
  | false => if full then {.inl (false,false),.inl (false,true),
      .inl (true,false),.inl (true,true)} else {.inl (false,false)}
  | true => {.inr false, .inr true}

def menu (full : Bool) : Pattern → Finset (List Letter)
  | [] => {[]}
  | d::w => (choices full d).biUnion fun i => (menu full w).image (List.cons i)

lemma choices_card (full i : Bool) : (choices full i).card =
    2^(if full then ax i else i.toNat) := by
  cases full <;> cases i <;> decide

lemma menu_card (full : Bool) (w : Pattern) :
    (menu full w).card ≤ 2^(if full then a w else q w) := by
  induction w with
  | nil => simp [menu]
  | cons d w ih =>
    rw [menu]
    refine card_biUnion_le.trans ((sum_le_sum (fun _ _ => card_image_le.trans ih)).trans ?_)
    rw [sum_const,smul_eq_mul,choices_card,←pow_add]
    cases full <;> simp

lemma choices_mem (full : Bool) (i : Letter) :
    (if full then i else erase i) ∈ choices full (kind i) := by
  rcases i with ⟨_|_,_|_⟩|(_|_) <;> cases full <;> decide

lemma menu_mem (full : Bool) (w : List Letter) :
    (if full then w else normWord w) ∈ menu full (patt w) := by
  induction w with
  | nil => simp [menu,normWord,patt]
  | cons d w ih =>
    change _ ∈ menu full (kind d :: patt w)
    rw [menu]
    apply mem_biUnion.mpr
    refine ⟨_, choices_mem full d, mem_image.mpr ⟨_,ih,?_⟩⟩
    cases full <;> rfl

def pairs (v z : Pattern) := menu false v ×ˢ menu true z

lemma pairs_card (v z : Pattern) : (pairs v z).card ≤ 2^(q v + a z) := by
  rw [pairs,card_product,pow_add]
  exact Nat.mul_le_mul (menu_card false v) (menu_card true z)

lemma pairs_mem (v z : List Letter) : (normWord v,z) ∈ pairs (patt v) (patt z) :=
  mem_product.mpr ⟨menu_mem false v,menu_mem true z⟩

end OscillatingBox
