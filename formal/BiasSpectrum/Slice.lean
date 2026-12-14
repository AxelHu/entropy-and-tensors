import BiasSpectrum.Suspend
import BiasSpectrum.PrimeTower

/-! The prime-field lower bound is unconditional. We work on the
single line of laws uniform away from zero and do not need to classify
the other laws in the space. -/
namespace BiasSpectrum
open Set Filter Topology
noncomputable section

open scoped BigOperators Classical
open scoped Ordinal

variable {κ A : Type} [DecidableEq κ] [Fintype κ] [AddCommGroup A]
  {N : ℕ} [NeZero N]

namespace Prime
variable (p : ℕ) [Fact p.Prime]

lemma line_zero : line p 0 = independent := by
  funext χ;simp [line,independent_apply]

lemma line_one : line p 1 = 1 := by
  funext χ;simp [line]

lemma line_mul (x y : ℝ) : line p (x*y) = line p x * line p y := by
  funext χ
  by_cases h : χ = 0 <;> simp [line,h]

def slice (d : ℕ) := line p ⁻¹' laws (Fin (d+2)) (ZMod p)

lemma slice_advance (k : ℕ) (x : ℝ) (hx : line p x ∈ laws (Fin k) (ZMod p)) :
    line p ((p:ℝ)⁻¹+(1-(p:ℝ)⁻¹)*x) ∈ laws (Fin (k+1)) (ZMod p) := by
  rw [←suspend_line,laws_reindex (finSuccEquiv k).symm]
  exact suspend_laws p hx

lemma slice_start : (p:ℝ)⁻¹ ∈ slice p 0 := by
  have h : line p 0 ∈ laws (Fin 1) (ZMod p) := by
    rw [line_zero]
    let f : (Fin 1 → ZMod p) →+ ZMod p := packHom (fun x => x 0) (fun _ _ => rfl)
    rw [← law_surjection f (fun u => ⟨fun _ => u,rfl⟩)]
    apply subset_closure
    apply mem_genuine
    intro i x y z
    have hi : i = 0 := Subsingleton.elim _ _
    subst i
    rfl
  simpa only [slice,mem_preimage,mul_zero,add_zero] using slice_advance p 1 0 h

lemma slice_last (d : ℕ) : (0:ℝ) ∈ stage (slice p d) (ω^(d:Rank)) := by
  have hp : 1 < (p:ℝ) := by exact_mod_cast (Fact.out : p.Prime).one_lt
  apply prime_tower (slice p) _ _ _ (inv_pos.mpr (zero_lt_one.trans hp)) (inv_lt_one_of_one_lt₀ hp)
    (slice_start p) _ d
  · intro n
    exact isClosed_closure.preimage (line_continuous p)
  · intro n x hx y hy
    change line p (x*y) ∈ laws _ _
    rw [line_mul]
    exact laws_mul hx hy
  · intro n
    change line p 1 ∈ laws _ _
    rw [line_one]
    exact laws_one
  · intro n x hx
    exact slice_advance p (n+2) x hx

theorem last {d : ℕ} (hk : Fintype.card κ = d+2) :
    independent ∈ stage (laws κ (ZMod p)) (ω^(d:Rank)) := by
  rw [laws_reindex (Fintype.equivFinOfCardEq hk).symm,←line_zero]
  have hs : line p '' slice p d ⊆ laws (Fin (d+2)) (ZMod p) := image_preimage_subset _ _
  exact stage_mono hs _ (stage_image (line_continuous p) (line_injective p) _
    (mem_image_of_mem _ (slice_last p d)))

#print axioms last
end Prime

end
end BiasSpectrum
