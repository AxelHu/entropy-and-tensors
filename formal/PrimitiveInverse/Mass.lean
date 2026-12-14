import PrimitiveInverse.Difference
import PrimitiveInverse.Equidistribution

/-! Only finite-coordinate tests are integrated. In the limit,
all such tests are invariant under translation by any fixed vector. -/
namespace PrimitiveInverse
open Set Filter Topology BiasSpectrum BiasSpectrum.Free
open scoped BigOperators Classical
noncomputable section

variable {κ : Type} [DecidableEq κ] {p : ℕ}
  {n : ℕ → κ → ℕ} {u : Ultrafilter ℕ} {s t : Finset κ}

namespace Frame
variable (B : Frame u p n t)

def readout (D : Finset B.Idx) (y : B.Point) : B.Output D :=
  fun s j => y ⟨s,j.val⟩

def pad (D : Finset B.Idx) (z : B.Output D) : B.Point :=
  fun j => if h : j ∈ D then z j.1 ⟨j.2,h⟩ else 0

variable [Fintype κ] [Fact p.Prime]

def freq (P : B.Point → ℝ) (r : ℕ) := 𝔼 x, P (B.sample r x)
def mass (P : B.Point → ℝ) := limUnder (u : Filter ℕ) (B.freq P)

lemma test_limit (d : Decay u p n t) (D : Finset B.Idx) (P : B.Output D → ℝ) :
    Tendsto (fun r => 𝔼 x, P (B.draw D r x)) u (𝓝 (𝔼 z, P z)) := by
  let Q := fun z : B.Output D => (P z : ℂ)
  have h : Tendsto (fun r => 𝔼 x, Q (B.draw D r x)) u (𝓝 (𝔼 z, Q z)) := by
    have e := eval_law (id : B.Output D → B.Output D) Q
    simp only [id] at e
    simp_rw [e,eval_law (B.draw D _) Q]
    exact tendsto_finset_sum _ fun χ _ =>
      tendsto_const_nhds.mul (tendsto_pi_nhds.mp (B.joint_limit d D) χ)
  have h' := (Complex.continuous_re.tendsto _).comp h
  simpa only [Function.comp_def,Complex.re_expect,Q,Complex.ofReal_re] using h'

variable {B} {P : B.Point → ℝ}

lemma mass_limit (d : Decay u p n t) (h : B.Cyl P) : Tendsto (B.freq P) u (𝓝 (B.mass P)) := by
  obtain ⟨D,hD⟩ := h
  have ht : Tendsto (B.freq P) u (𝓝 (𝔼 z, P (B.pad D z))) := by
    refine (B.test_limit d D (fun z => P (B.pad D z))).congr' (Eventually.of_forall fun r => ?_)
    exact Finset.expect_congr rfl fun x _ => hD _ _ (fun j hj => by rw [pad,dif_pos hj];rfl)
  rw [mass,ht.limUnder_eq]
  exact ht

lemma mass_shift (d : Decay u p n t) (h : B.Cyl P) (v : B.Point) :
    Tendsto (fun r => 𝔼 x, P (B.sample r x + v)) u (𝓝 (B.mass P)) := by
  obtain ⟨D,hD⟩ := h
  let Q := fun z => P (B.pad D z)
  have ht : Tendsto (B.freq P) u (𝓝 (𝔼 z, Q z)) := by
    refine (B.test_limit d D Q).congr' (Eventually.of_forall fun r => ?_)
    exact Finset.expect_congr rfl fun x _ => hD _ _ (fun j hj => by rw [pad,dif_pos hj];rfl)
  have he : (𝔼 z, Q (z+B.readout D v)) = 𝔼 z, Q z :=
    Fintype.expect_equiv (Equiv.addRight _) _ _ (fun _ => rfl)
  rw [mass,ht.limUnder_eq,←he]
  refine (B.test_limit d D (fun z => Q (z+B.readout D v))).congr' (Eventually.of_forall
    fun r => ?_)
  exact Finset.expect_congr rfl fun x _ => hD _ _ (fun j hj => by rw [pad,dif_pos hj];rfl)

#print axioms mass_shift

end Frame

end
end PrimitiveInverse
