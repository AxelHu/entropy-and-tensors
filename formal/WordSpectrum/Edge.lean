import WordSpectrum.Bands
import WordSpectrum.Associative

/-! The unique path along the first superdiagonal evaluates one ordered tensor monomial. -/
noncomputable section
namespace WordSpectrum
open BiasSpectrum Set Filter Topology
open scoped BigOperators Classical Ordinal

variable {k n : ℕ} {R : Type} [CommRing R]

def edge (u : Fin k → R) : Square k R :=
  Matrix.of fun i j => if h : i.val+1 = j.val then u ⟨i.val, by omega⟩ else 0

lemma edge_band (u : Fin k → R) : Band 1 (edge u) := by
  intro i j hj
  simp only [edge,Matrix.of_apply,dif_neg (show i.val+1 ≠ j.val by omega)]

lemma edge_add (u v : Fin k → R) : edge (u+v) = edge u + edge v := by
  ext i j
  by_cases h : i.val+1 = j.val <;> simp [edge,h]

@[simp] lemma edge_zero : edge (0 : Fin k → R) = 0 := by
  ext i j;simp [edge]

lemma edge_step (u : Fin k → R) (V : Square k R) (i : Fin k) (j : Fin (k+1)) :
    (edge u * V) i.castSucc j = u i * V i.succ j := by
  rw [Matrix.mul_apply,Finset.sum_eq_single i.succ]
  · simp [edge]
  · intro t _ ht
    have he : i.castSucc.val+1 ≠ t.val := fun h => ht (Fin.ext h.symm)
    rw [edge,Matrix.of_apply,dif_neg he,zero_mul]
  · simp

lemma unique_path (x : Fin n → Fin k → R) (s : Fin (k+1)) (h : s.val+n = k) :
    chain (edge ∘ x) s (Fin.last k) =
      ∏ i : Fin n, x i ⟨s.val+i.val,by omega⟩ := by
  induction n generalizing s with
  | zero =>
    have he : s = Fin.last k := Fin.ext (by simpa using h)
    simp [chain,he]
  | succ n ih =>
    let i : Fin k := ⟨s.val,by omega⟩
    rw [chain,List.ofFn_succ,List.prod_cons,Fin.prod_univ_succ]
    change (edge (x 0) * chain (edge ∘ (fun j : Fin n => x j.succ))) i.castSucc (Fin.last k) = _
    rw [edge_step,ih _ _ (by simp [i];omega)]
    congr 1
    apply Finset.prod_congr rfl
    intro j _
    congr 1
    ext;simp [i];omega

theorem edge_product (x : Fin k → Fin k → R) :
    chain (edge ∘ x) 0 (Fin.last k) = ∏ i, x i i := by
  simpa using unique_path x 0 (by simp)

end WordSpectrum
