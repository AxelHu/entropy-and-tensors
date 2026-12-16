import OscillatingBox.Peak
import OscillatingBox.Weights
import OscillatingBox.Lift

/-! Every address reaches a good pattern; summing the resulting covers. -/
noncomputable section
namespace OscillatingBox
open Finset Metric Filter Topology
open scoped Classical NNReal ENNReal

variable {t : ℝ} {K : Set Plane} {L : Set Space}

lemma Fixed.words (hf : Fixed (F t) K) (x : Plane) (hx : x ∈ K)
    (n : ℕ) : ∃ w : List Letter, w.length = n ∧ ∃ y ∈ K, w.foldr (F t) y = x := by
  induction n generalizing x with
  | zero => exact ⟨[],rfl,x,hx,rfl⟩
  | succ n ih =>
    obtain ⟨i,y,hy,rfl⟩ := hf.peel hx
    obtain ⟨w,hw,z,hz,rfl⟩ := ih y hy
    exact ⟨i::w,by simp [hw],z,hz,rfl⟩

lemma Fixed.push (hf : Fixed (F t) K) (w : List Letter) {x : Plane} (hx : x ∈ K) :
    w.foldr (F t) x ∈ K := by
  induction w with
  | nil => exact hx
  | cons d w ih => exact hf.step d ih

def unionPat (t : ℝ) (n k : ℕ) : Set Plane := ⋃ w ∈ chosen n k, cylinders t w

lemma address (hf : Fixed (F t) K) (hb : K ⊆ box) (n : ℕ) :
    K ⊆ ⋃ k ∈ range (n+1), unionPat t n k := by
  intro x hx
  obtain ⟨w,hw,y,hy,rfl⟩ := hf.words x hx n
  obtain ⟨v,z,hvz,hg⟩ := reach n n [] (by simp) (by simp [D]) (by simp [D])
    (patt w) (by simp [patt,hw])
  rw [List.nil_append] at hg
  obtain ⟨v',z',rfl,hv',_⟩ := List.map_eq_append_iff.mp hvz
  refine Set.mem_iUnion₂.mpr ⟨v.length,mem_range.mpr (Nat.lt_succ_of_le hg.2.2),?_⟩
  refine Set.mem_iUnion₂.mpr ⟨v,mem_filter.mpr ⟨pattern_mem v,hg⟩,?_⟩
  exact ⟨v',hv',_,hb (hf.push z' hy),List.foldr_append.symm⟩

lemma cheap (hf : Fixed (F t) K) (hb : K ⊆ box)
    {r p : ℕ} (ht : Near t r p) :
    Budget (r^2) (mass (r^2)*cost (r^2) r) K := by
  have h (k : ℕ) : Budget (r^2)
      ((∑ w ∈ chosen (r^2) k,weight w) * cost (r^2) r) (unionPat t (r^2) k) := by
    rw [sum_mul]
    exact Budget.sum _ _ _ (fun w hw => peak_budget ht (mem_filter.mp hw).2)
  rw [mass,sum_mul]
  exact (Budget.sum _ _ _ (fun k _ => h k)).restrict (address hf hb _)

lemma cheap_space (hf : Fixed (G t) L) (hb : L ⊆ cube)
    {r p : ℕ} (ht : Near t r p) :
    Budget (r^2) (mass (r^2)*cost (r^2) r * 6^(r^2/80+1)) L :=
  lift_budget hf hb (cheap (fixed_plane hf) (plane_box hb) ht)

end OscillatingBox
