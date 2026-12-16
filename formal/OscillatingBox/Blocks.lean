import OscillatingBox.Cells
import OscillatingBox.Grid
import OscillatingBox.Menu

/-! Splitting at an arbitrary prefix and counting the remaining labels. -/
noncomputable section
namespace OscillatingBox
open Finset Metric Filter Topology
open scoped Classical NNReal ENNReal

def cylinders (t : ℝ) (w : Pattern) : Set Plane :=
  {x | ∃ u : List Letter, patt u = w ∧ ∃ y ∈ box, u.foldr (F t) y = x}

def basePoint (t : ℝ) (r B : ℕ) (u : List Letter × List Letter) (k : ℕ) : Plane :=
  let P := (u.1++u.2).foldr (F t) (0,0)
  (P.1, P.2 + k * s (B+r))

def block (t : ℝ) (r : ℕ) (v z : Pattern) (u : List Letter × List Letter)
    (k : Fin (2^(b v+r+1))) : Set Plane :=
  tile (r^2) (v++z) (basePoint t r (b v) u k.val)

lemma assign {t : ℝ} {r p : ℕ} (ht : Near t r p) (v z : List Letter) (x : Plane)
    (hx : x ∈ box) :
    ∃ k, (v++z).foldr (F t) x ∈ block t r (patt v) (patt z) (normWord v,z) k := by
  obtain ⟨i,j,hi,hj,he⟩ := digits t v
  obtain ⟨k,e,h₀,h₁⟩ := shift_code ht hi hj
  refine ⟨k,x,hx,e,h₀,?_⟩
  have h' := word_eval t (normWord v ++ z) x
  have hm : patt (normWord v ++ z) = patt v ++ patt z := by
    rw [show patt (normWord v ++ z) = patt (normWord v) ++ patt z from List.map_append,
      norm_patt]
  rw [hm,List.foldr_append] at h'
  rw [List.foldr_append,he,h₁,h']
  dsimp only [basePoint]
  ext <;> simp only; ring

lemma cylinders_cover {t : ℝ} {r p : ℕ} (ht : Near t r p) (v z : Pattern) :
    cylinders t (v ++ z) ⊆ ⋃ u ∈ pairs v z, ⋃ k ∈ univ, block t r v z u k := by
  rintro _ ⟨w,hw,x,hx,rfl⟩
  obtain ⟨v',z',rfl,rfl,rfl⟩ := List.map_eq_append_iff.mp hw
  obtain ⟨k,hk⟩ := assign ht v' z' x hx
  exact Set.mem_iUnion₂.mpr ⟨_,pairs_mem v' z',
    Set.mem_iUnion₂.mpr ⟨k,mem_univ _,hk⟩⟩

lemma cylinders_cost {t : ℝ} {r p : ℕ} (ht : Near t r p) (v z : Pattern)
    (hw : good (r^2) (v++z)) :
    Budget (r^2) (2^(q v + a z) * (2^(b v+r+1) * tiles (r^2) (v++z)))
      (cylinders t (v++z)) := by
  have h1 (u : List Letter × List Letter) :
      Budget (r^2) (2^(b v+r+1) * tiles (r^2) (v++z))
        (⋃ k ∈ univ, block t r v z u k) := by
    have hh := Budget.sum univ (block t r v z u) (fun _ => tiles (r^2) (v++z))
      (fun k _ => tile_cover hw (basePoint t r (b v) u k.val))
    simpa only [sum_const,card_univ,Fintype.card_fin,smul_eq_mul] using hh
  have h2 := Budget.sum (pairs v z) (fun u => ⋃ k ∈ univ, block t r v z u k)
    (fun _ => 2^(b v+r+1) * tiles (r^2) (v++z)) (fun u _ => h1 u)
  rw [sum_const,smul_eq_mul] at h2
  exact (h2.restrict (cylinders_cover ht v z)).cost
    (Nat.mul_le_mul_right _ (pairs_card v z))

end OscillatingBox
