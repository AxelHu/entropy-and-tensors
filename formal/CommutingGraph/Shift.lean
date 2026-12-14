import CommutingGraph.Pivot
import CommutingGraph.Drum
import CommutingGraph.Tests

/-! One lamp gives many distinct commutators against each nonidentity shift. -/
noncomputable section
namespace CommutingGraph
open Subgroup Finset
open scoped Classical BigOperators

variable {H : Type*} [Group H]

open scoped commutatorElement
variable [Fintype H]

namespace Drum

variable {m k : ℕ} [NeZero m] [NeZero k]

def lamp (t : ZMod k) : Drum m k := ⟨fun i => if i = 0 then t else 0,0⟩

omit [NeZero m] [NeZero k] in
lemma lamp_inj {x : Drum m k} (hx : x ∉ base m k) :
    Function.Injective (fun t : ZMod k => ⁅x,lamp (m:=m) t⁆) := by
  intro a b he
  have ht := commutatorElement_eq_one_iff_mul_comm.mp
    ((comm_eq x (lamp (m:=m) b) (lamp (m:=m) a)).mp he)
  have hz : x.a ≠ 0 := mt (mem_base x).mpr hx
  have eq := congrArg (fun y : Drum m k => y.f 0) ht
  change x.f 0 + (-(lamp (m:=m) b).f (0+x.a-(lamp (m:=m) b).a) + (lamp (m:=m) a).f (0+x.a+ -(lamp (m:=m) b).a)) =
    -(lamp (m:=m) b).f (0-(lamp (m:=m) b).a) + (lamp (m:=m) a).f (0+ -(lamp (m:=m) b).a) +
      x.f (0+ (-(lamp (m:=m) b).a + (lamp (m:=m) a).a)) at eq
  simp [lamp,hz] at eq
  exact (neg_add_eq_zero.mp eq).symm

lemma shift_index {x : Drum m k} (hx : x ∉ base m k) : k ≤ (centralizer {x}).index := by
  have hi : ∀ t : ZMod k, ⁅x,lamp (m:=m) t⁆ ∈ rowSet ⊤ x :=
    fun t => Finset.mem_image.mpr ⟨lamp (m:=m) t,cells_mem.mpr (mem_top _),rfl⟩
  have hb := Fintype.card_le_of_injective (fun t : ZMod k =>
    (⟨_,hi t⟩ : ↥(rowSet ⊤ x))) (fun _ _ e => lamp_inj hx (congrArg Subtype.val e))
  simpa only [ZMod.card,Fintype.card_coe,row_index] using hb

lemma shift_thin (m k : ℕ) [NeZero m] [NeZero k] : thin (base m k) (k:ℝ)⁻¹ := by
  intro x hx
  rw [central_count,←div_le_iff₀ (size_pos _)]
  change chance x ≤ (k:ℝ)⁻¹
  rw [←one_div,le_div_iff₀ (Nat.cast_pos.mpr (NeZero.pos _)),←chance_mul x]
  exact mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (shift_index hx)) (chance_pos _).le

lemma vertex_atom (m k : ℕ) [NeZero m] [NeZero k] (T : Test) :
    mass (base m k) ⊥ T.E ∅ = 1 / ((m:ℝ)^T.v) := by
  have hw (f : T.V → Drum m k) : weight (base m k) ⊥ T.E ∅ f =
      if inside (base m k) f then 1 else 0 := by
    rw [exact_weight]
    by_cases h : inside (base m k) f
    · have hc : holds ⊥ T.E f :=
        fun a _ => mem_bot.mpr (commute_base _ _ (h a.1) (h a.2))
      simp [h,hc]
    simp [h]
  unfold mass
  simp only [hw]
  rw [inside_mean (base m k) (fun _ : T.V → Drum m k => 1),base_index,
    Finset.expect_const Finset.univ_nonempty]
  rfl

end Drum

end CommutingGraph
