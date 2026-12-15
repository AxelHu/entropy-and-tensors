import SimilarityDimension.Snapshots

/-! Truncating and continuing words at lengths which may vary on the source space. -/

noncomputable section
namespace SimilarityDimension
open Finset
open scoped Classical
open PadicOverlap PadicOverlap.Law DiagonalOverlap DiagonalDimension

variable {A : Type*} {m n k : ℕ} (d : A)

def front (k : ℕ) (x : W A n) (i : Fin k) :=
  if h : i.val < n then x ⟨i.val,h⟩ else d

def pad (x : W A k) (y : W A n) (i : Fin n) :=
  if h : i.val < k then x ⟨i.val,h⟩ else y ⟨i.val-k,by omega⟩

@[simp] lemma front_self (x : W A n) : front d n x = x := by
  funext i
  simp [front]

lemma front_of_front (x : W A n) (h : m ≤ k) :
    front d m (front d k x) = front d m x := by
  funext i
  rw [front,dif_pos (by omega)]
  rfl

@[simp] lemma front_cat (x : W A m) (y : W A n) : front d m (cat (x,y)) = x := by
  funext i
  rw [front,dif_pos (by omega)]
  exact Fin.append_left _ _ i

lemma pad_first (x : W A k) (y : W A n) (h : k ≤ n) : front d k (pad x y) = x := by
  funext i
  rw [front,dif_pos (by omega)]
  simp [pad]

lemma pad_split (x : W A k) (y : W A (k+n)) :
    pad x y = cat (x,front d n y) := by
  funext i
  refine Fin.addCases (fun j => ?_) (fun j => ?_) i
  · simp [cat,pad]
  simp [cat,pad,front]
  intro h
  omega

variable [Fintype A] (μ : Law A)

lemma maps_front (h : k ≤ n) : maps (words μ n) (words μ k) (front d k) := by
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le h
  intro f
  rw [←maps_cat μ k j (fun z => f (front d k z))]
  change mean _ (fun z : W A k × W A j => f (front d k (cat (z.1,z.2)))) = _
  simp_rw [front_cat]
  exact maps_fst _ _ f

include d in
lemma maps_pad (h : k ≤ n) :
    maps (indep (words μ k) (words μ n)) (words μ n) (fun z => pad z.1 z.2) := by
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le h
  intro f
  simp_rw [pad_split d]
  exact ((maps_pair _ _ (maps_id _) (maps_front d μ (by omega : j ≤ k+j))).action
    (maps_cat μ k j)) f

end SimilarityDimension
