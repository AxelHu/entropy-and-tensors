import Anticipation.Slots
import Mathlib.SetTheory.Cardinal.Finite

/-! Cylinder sections obtained from finite labels and from injective binary families. -/
open Finset
namespace Anticipation
set_option maxHeartbeats 1200000

abbrev Labels (U : Finset ℕ) := U → Bool

def Same (x y : Stream) (n : ℕ) := ∀ i < n, pixel x i = pixel y i

def Apart (F : Finset Stream) (n : ℕ) :=
  ∀ x ∈ F, ∀ y ∈ F, Same x y n → x = y

theorem Same.refl (x : Stream) (n : ℕ) : Same x x n := fun _ _ => rfl

theorem Same.symm {x y : Stream} {n : ℕ} (h : Same x y n) :
    Same y x n := fun i hi => (h i hi).symm

theorem Same.trans {x y z : Stream} {n : ℕ} (h : Same x y n) (g : Same y z n) :
    Same x z n := fun i hi => (h i hi).trans (g i hi)

theorem Same.weaken {x y : Stream} {n m : ℕ} (h : Same x y n) (u : m ≤ n) :
    Same x y m := fun i hi => h i (hi.trans_le u)

theorem cards (U : Finset ℕ) : Fintype.card (Labels U) = 2 ^ U.card := by
  simp [Labels]

theorem label_cover {α : Type} [Fintype α] (n : ℕ) (P : Stream → Prop)
    (g : Stream → α) (h : ∀ x y, P x → P y → g x = g y → Same x y n) :
    ∃ S : Finset Stream, S.card ≤ Fintype.card α ∧
      (∀ y ∈ S, P y) ∧ ∀ x, P x → ∃ y ∈ S, Same x y n := by
  classical
  let U := univ.filter (fun a => ∃ x, P x ∧ g x = a)
  have hg (a : U) : ∃ x, P x ∧ g x = a := (mem_filter.mp a.2).2
  choose f hf using hg
  refine ⟨univ.image f, card_image_le.trans ?_,?_,?_⟩
  · rw [card_univ,Fintype.card_coe]
    exact card_le_univ _
  · intro y hy
    obtain ⟨a,_,rfl⟩ := mem_image.mp hy
    exact (hf a).1
  · intro x hx
    let a : U := ⟨g x,mem_filter.mpr ⟨mem_univ _,x,hx,rfl⟩⟩
    exact ⟨f a,mem_image_of_mem _ (mem_univ _),h x _ hx (hf a).1 (hf a).2.symm⟩

theorem label_pack (U : Finset ℕ) (n : ℕ) (P : Stream → Prop)
    (f : Labels U → Stream) (hf : ∀ u, P (f u))
    (sep : ∀ u v, Same (f u) (f v) n → u = v) :
    ∃ S : Finset Stream, S.card = 2 ^ U.card ∧ (∀ y ∈ S, P y) ∧ Apart S n := by
  classical
  have hinj : Function.Injective f := fun u v h => sep u v (by rw [h]; exact Same.refl _ _)
  refine ⟨univ.image f,?_,?_,?_⟩
  · rw [card_image_of_injective _ hinj,card_univ,cards]
  · intro y hy; obtain ⟨u,_,rfl⟩ := mem_image.mp hy
    exact hf u
  · intro x hx y hy hh
    obtain ⟨u,_,rfl⟩ := mem_image.mp hx
    obtain ⟨v,_,rfl⟩ := mem_image.mp hy
    exact congrArg f (sep u v hh)

def cost (n : ℕ) := 2 * Nat.sqrt n + 2

noncomputable def report (a b : ℕ) (x : Stream) :
    Labels (Ico a b) × Labels (exceptions a b) := by
  classical
  exact (fun i => if fringe a b (atBlock i) then (pixel x i).1 else x i,
         fun i => (pixel x i).2)

theorem unpack {a b : ℕ} {x y : Stream} (h : report a b x = report a b y)
    (i : ℕ) (hi : i ∈ Ico a b) : pixel x i = pixel y i := by
  classical
  let e := atBlock i
  have he : block e i := atBlock_mem i
  by_cases u : fringe a b e
  · apply Prod.ext
    · have v := congrFun (congrArg Prod.fst h) ⟨i,hi⟩
      simpa only [report,show fringe a b (atBlock i) from u,if_true] using v
    · by_cases m : marked e i
      · exact congrFun (congrArg Prod.snd h) ⟨i,exceptional u hi m⟩
      · apply Bool.eq_iff_iff.mpr
        rw [place he,place he]
        exact ⟨fun h => by obtain ⟨_,j,hj,eq,_⟩ := h; exact (m ⟨j,hj,eq⟩).elim,
                fun h => by obtain ⟨_,j,hj,eq,_⟩ := h; exact (m ⟨j,hj,eq⟩).elim⟩
  · refine depends he ?_
    intro j hj
    have v := congrFun (congrArg Prod.fst h) ⟨j,inside u he hi j hj⟩
    simpa only [report,atBlock_eq hj,if_neg u] using v

theorem cylinders_upper (a b : ℕ) (x : Stream) :
    ∃ S : Finset Stream, S.card ≤ 2 ^ (b-a+cost (b-a)) ∧
      (∀ y ∈ S, Same y x a) ∧ ∀ z, Same z x a → ∃ y ∈ S, Same z y b := by
  apply Exists.imp _ (label_cover b (fun z => Same z x a) (report a b) ?_)
  · intro S hs
    refine ⟨hs.1.trans ?_,hs.2⟩
    rw [Fintype.card_prod, cards,cards,Nat.card_Ico, ← pow_add]
    exact Nat.pow_le_pow_right (by decide) (Nat.add_le_add_left (outcard a b) _)
  · intro z y hz hy hr i hi
    by_cases t : i < a
    · exact (hz.trans hy.symm) i t
    · exact unpack hr i (mem_Ico.mpr ⟨not_lt.mp t,hi⟩)

end Anticipation
