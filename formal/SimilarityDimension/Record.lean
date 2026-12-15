import SimilarityDimension.Blocks

/-! A finite multiplicity code for the sum of any prescribed number of words with identical side data. -/

noncomputable section
namespace SimilarityDimension
open Finset
open scoped Classical
open PadicOverlap PadicOverlap.Law DiagonalOverlap DiagonalDimension

variable {A E : Type*} [Fintype A] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {m n : ℕ}

namespace SIFS
variable (D : SIFS A E)

open Module
variable [FiniteDimensional ℝ E]

variable (V : Submodule ℝ E) {k : ℕ} {c d : ℝ} {b f : ℕ}

structure Record (n k : ℕ) (c : ℝ) (b : ℕ) where
  label : W A n → W A n
  reveal : ∀ x y, label x = label y → D.color V x = D.color V y
  price : (D.law n).H label ≤ c
  book : W A n → Finset E
  cap : ∀ x, (book x).card ≤ b
  inside : ∀ v (x : Fin k → W A n), (∀ i, label (x i) = label v) →
    (∑ i, D.sideP V (x i)) ∈ book v

def colorH (n : ℕ) := (D.law n).H (D.color V)

def singleBook (n k : ℕ) : D.Record V n k (D.colorH V n) ((k+1)^(Fintype.card (W A n))) where
  label := representative (D.color V)
  reveal _ _ := (representative_eq (D.color V) _ _).mp
  price := le_of_eq ((D.law n).H_congr (representative_eq _))
  book _ := univ.image fun r : W A n → Fin (k+1) => ∑ a, (r a).val • D.sideP V a
  cap _ := card_image_le.trans (by simp)
  inside _ x _ := mem_image.mpr ⟨counts x,mem_univ _,(sum_counts x (D.sideP V)).symm⟩

def emptyBook (k : ℕ) : D.Record V 0 k 0 1 where
  label := id
  reveal _ _ e := congrArg _ e
  price := by
    refine ((D.law 0).H_bound id).trans ?_
    simp
  book _ := {0}
  cap _ := by simp
  inside _ x _ := by simp [sideP,P,B,trn]

variable {D V}
namespace Record
variable (L : D.Record V n k c b) (H : D.Record V m k d f)

def paste (h : D.Stable V) : D.Record V (n+m) k (c+d) (b*f) :=
  let u := (Fin.appendEquiv (α:=A) n m).symm
  let q (z : W A (n+m)) := (L.label (u z).1,H.label (u z).2)
  { label := representative q
    reveal := by
      intro x y e
      have he := Prod.mk.inj ((representative_eq q _ _).mp e)
      have hz (z : W A (n+m)) : cat (u z) = z := u.symm_apply_apply z
      exact (congrArg (D.color V) (hz x).symm).trans
        ((D.color_cat V h (L.reveal _ _ he.1) (H.reveal _ _ he.2)).trans
          (congrArg (D.color V) (hz y)))
    price := by
      rw [(D.law (n+m)).H_congr (representative_eq q),←(maps_cat D.μ n m).entropy]
      have he : (fun z : W A n × W A m => q (cat z)) =
          finer (fun z => L.label z.1) (fun z => H.label z.2) := by
        funext z
        change (L.label (u (u.symm z)).1,H.label (u (u.symm z)).2) = _
        rw [Equiv.apply_symm_apply]
        rfl
      rw [he]
      exact (H_pair_le _ _ _).trans (add_le_add
        (((maps_fst _ _).entropy _).le.trans L.price)
        (((maps_snd _ _).entropy _).le.trans H.price))
    book v := ((L.book (u v).1) ×ˢ (H.book (u v).2)).image
        (fun p => (D.L (u v).2)⁻¹ • p.1 + D.sideRot V (u v).1 p.2)
    cap v := card_image_le.trans (by
      rw [card_product];exact Nat.mul_le_mul (L.cap _) (H.cap _))
    inside := by
      intro v x hx
      have he i := Prod.mk.inj ((representative_eq q _ _).mp (hx i))
      let X i := (u (x i)).1
      let Y i := (u (x i)).2
      refine mem_image.mpr ⟨(∑ i, D.sideP V (X i),∑ i, D.sideP V (Y i)),mem_product.mpr ⟨L.inside _ X (fun i => (he i).1),
        H.inside _ Y (fun i => (he i).2)⟩,?_⟩
      refine (D.sum_cat V h (u v).1 (u v).2 X Y (fun i => L.reveal _ _ (he i).1)
        (fun i => H.reveal _ _ (he i).2)).symm.trans ?_
      exact sum_congr rfl (fun i _ => congrArg (D.sideP V) (u.symm_apply_apply (x i))) }

end Record

end SIFS

end SimilarityDimension
