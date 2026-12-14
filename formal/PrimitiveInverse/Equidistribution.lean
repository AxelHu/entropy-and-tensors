import PrimitiveInverse.Frame
import BiasSpectrum.Conductor

/-! The induction hypothesis on the smaller supports makes every
finite list of primitive coordinates jointly uniform. Deleting terms
away from a maximal support costs no Cauchy–Schwarz power. -/
namespace PrimitiveInverse
open Set Filter Topology BiasSpectrum BiasSpectrum.Free
open scoped BigOperators Classical
noncomputable section

variable {κ : Type} [DecidableEq κ] {p : ℕ}
  {n : ℕ → κ → ℕ} {u : Ultrafilter ℕ} {s t : Finset κ}

namespace Frame
variable (B : Frame u p n t)

variable [Fact p.Prime]

def Decay [Fintype κ] (u : Ultrafilter ℕ) (p : ℕ) [Fact p.Prime] (n : ℕ → κ → ℕ) (t : Finset κ) :=
  ∀ s : Finset κ, s ⊆ t → s.Nonempty → ∀ f ∈ forms p n s, f ∉ low u p n s →
    Tendsto (fun r => bias ZMod.stdAddChar (f r)) u (𝓝 0)

private lemma dot {I : Type} [Fintype I] (χ : AddChar (I → ZMod p) ℂ) (hne : χ ≠ 0) :
    ∃ c : I → ZMod p, (∃ i, c i ≠ 0) ∧
      ∀ x : I → ZMod p, χ x = ZMod.stdAddChar (∑ i, c i*x i) := by
  choose c hc using fun i : I => from_root (N:=p) (z:=χ (Pi.single i 1))
    (by rw [←χ.map_nsmul_eq_pow,ZModModule.char_nsmul_eq_zero p,χ.map_zero_eq_one])
  have he : ∀ x : I → ZMod p, χ x = ZMod.stdAddChar (∑ i, c i*x i) := by
    intro x
    induction x using Pi.single_induction with
    | zero => simp
    | add x y hx hy =>
      simp only [Pi.add_apply,mul_add,Finset.sum_add_distrib,AddChar.map_add_eq_mul,hx,hy]
    | single i a =>
      have h : (Pi.single i a : I → ZMod p) = a.val • (Pi.single i 1 : I → ZMod p) := by
        rw [←Pi.single_smul,Nat.smul_one_eq_cast,ZMod.natCast_zmod_val]
      rw [Finset.sum_eq_single i]
      · rw [Pi.single_eq_same,h,χ.map_nsmul_eq_pow,←hc]
        conv_rhs => rw [mul_comm,← ZMod.natCast_zmod_val a,← nsmul_eq_mul,
          AddChar.map_nsmul_eq_pow]
      · intro j _ hj; rw [Pi.single_eq_of_ne hj,mul_zero]
      · simp
  refine ⟨c,?_,he⟩
  by_contra! hz
  apply hne;ext x;rw [he];simp [hz]

def grouped (D : Finset B.Idx) (s : Slot κ) := {j : B.J s // (⟨s,j⟩ : B.Idx) ∈ D}

instance groupedFinite (D : Finset B.Idx) (s : Slot κ) : Fintype (B.grouped D s) := by
  let e : B.grouped D s → D := fun j => ⟨⟨s,j.val⟩,j.property⟩
  exact Fintype.ofInjective e (by
    intro a b h;apply Subtype.ext;exact eq_of_heq (Sigma.mk.inj_iff.mp (congrArg Subtype.val h)).2)

abbrev Output (D : Finset B.Idx) := ∀ s, B.grouped D s → ZMod p

def mapBlock (D : Finset B.Idx) (r : ℕ) (s : Slot κ) (x : Data p (n r)) :
    B.grouped D s → ZMod p := fun i => B.b s i.val r x

def draw (D : Finset B.Idx) (r : ℕ) (x : Data p (n r)) : B.Output D :=
  fun s => B.mapBlock D r s x

lemma block_real (D : Finset B.Idx) (r : ℕ) : Realizes (B.mapBlock D r) := by
  intro s
  constructor
  · intro i hi x y z;funext j;exact (forms_at (B.mem s j.val) r).1 i hi x y z
  · intro i hi x y;funext j;exact (forms_at (B.mem s j.val) r).2 i hi x y

variable [Fintype κ]

lemma block_decay (d : Decay u p n t) (D : Finset B.Idx) (s : Slot κ)
    (χ : AddChar (B.grouped D s → ZMod p) ℂ) (hne : χ ≠ 0) :
    Tendsto (fun r => bias χ (B.mapBlock D r s)) u (𝓝 0) := by
  obtain ⟨c,⟨j,hj⟩,he⟩ := dot χ hne
  let f := ∑ i : B.grouped D s, c i • B.b s i.val
  have hf : f ∈ forms p n s.val :=
    Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (B.mem _ _)
  have hn : f ∉ low u p n s.val :=
    fun h => hj (B.free s (fun i : B.grouped D s => i.val) Subtype.val_injective c h j)
  have h := d s.val (B.sub s j.val) s.property f hf hn
  simpa only [bias,mean,he,mapBlock,f,Finset.sum_apply,Pi.smul_apply,smul_eq_mul] using h

lemma joint_limit (d : Decay u p n t) (D : Finset B.Idx) :
    Tendsto (fun r => law (B.draw D r)) u (𝓝 independent) := by
  apply tendsto_pi_nhds.mpr
  intro χ
  rw [independent_apply]
  by_cases hχ : χ = 0
  · subst χ;simp [law_zero]
  rw [if_neg hχ,tendsto_zero_iff_norm_tendsto_zero]
  obtain ⟨s,hs,he⟩ := maximal_block hχ
  refine squeeze_zero (fun r => norm_nonneg _) (fun r => ?_) (B.block_decay d D s _ hs)
  have h := retain (B.block_real D r) χ s.val
  simpa only [draw,bias,law,mean,he,assemble] using h

end Frame

end
end PrimitiveInverse
