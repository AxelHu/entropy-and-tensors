import DiagonalDimension.Word
import DiagonalOverlap.Refresh

/-! Reading a block at an absolute age, independently of its two neighbours. -/
noncomputable section
namespace DiagonalDimension
open Finset
open scoped Classical
open PadicOverlap PadicOverlap.Law
open DiagonalOverlap

variable {A : Type*} {l t n a : ℕ} (d : A)

def clock (i : Fin t) := t-1-i.val

def atAge (w : W A t) (j : ℕ) := if h : j < t then w ⟨t-1-j,by omega⟩ else d

def readBlock (a n : ℕ) (w : W A t) (j : Fin n) := atAge d w (a+n-1-j.val)

def sites (t a n : ℕ) : Finset (Fin t) := univ.filter fun i => a ≤ clock i ∧ clock i < a+n

def merge (x : W A l) (y : W A n) (z : W A a) := cat (x,cat (y,z))

lemma readBlock_at (h : n+a ≤ t) (w : W A t) (j : Fin n) :
    readBlock d a n w j = w ⟨t-(n+a)+j.val,by omega⟩ := by
  rw [readBlock,atAge,dif_pos (by omega)]
  exact congrArg w (Fin.ext (by dsimp;omega))

lemma readBlock_mid (x : W A l) (y : W A n) (z : W A a) :
    readBlock d a n (merge x y z) = y := by
  funext j
  rw [readBlock_at d (by omega)]
  have he : (⟨l+(n+a)-(n+a)+j.val,by omega⟩ : Fin (l+(n+a))) =
      Fin.natAdd l (j.castAdd a) := Fin.ext (by simp)
  rw [he]
  simp [merge,cat]

lemma readBlock_end (x : W A l) (y : W A n) (z : W A a) :
    readBlock d 0 a (merge x y z) = z := by
  funext j
  rw [readBlock_at d (by omega)]
  have he : (⟨l+(n+a)-(a+0)+j.val,by omega⟩ : Fin (l+(n+a))) =
      Fin.natAdd l (Fin.natAdd n j) := Fin.ext (by dsimp;omega)
  rw [he]
  simp [merge,cat]

lemma refresh_mid (x : W A l) (y : W A n) (z : W A a) (w : W A (l+(n+a))) :
    refresh (sites _ a n) (merge x y z) w = merge x (readBlock d a n w) z := by
  funext i
  refine Fin.addCases ?_ ?_ i
  · intro j
    have h : j.castAdd (n+a) ∉ sites (l+(n+a)) a n := by simp [sites,clock];omega
    simp [refresh,h,merge,cat]
  · intro k
    refine Fin.addCases ?_ ?_ k
    · intro j
      have h : Fin.natAdd l (j.castAdd a) ∈ sites (l+(n+a)) a n := by simp [sites,clock];omega
      simp [refresh,h,merge,cat,readBlock_at d (by omega : n+a ≤ l+(n+a))]
      exact congrArg w (Fin.ext (by simp))
    · intro j
      have h : Fin.natAdd l (Fin.natAdd n j) ∉ sites (l+(n+a)) a n := by simp [sites,clock];omega
      simp [refresh,h,merge,cat]

variable [Fintype A] (μ : Law A)

lemma maps_merge (l n a : ℕ) :
    maps (indep (words μ l) (indep (words μ n) (words μ a))) (words μ (l+(n+a)))
      (fun w => merge w.1 w.2.1 w.2.2) :=
  (maps_pair _ _ (maps_id _) (maps_cat μ n a)).action (maps_cat μ l (n+a))

lemma maps_readBlock (h : n+a ≤ t) :
    maps (words μ t) (words μ n) (readBlock d a n) := by
  obtain ⟨l,rfl⟩ : ∃ l, t = l+(n+a) := ⟨t-(n+a),by omega⟩
  intro f
  rw [←maps_merge μ l n a (fun w => f (readBlock d a n w))]
  simp_rw [readBlock_mid]
  exact ((maps_snd _ _).action (maps_fst _ _)) f

end DiagonalDimension
