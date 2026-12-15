import SteinerMatching.Barrier
import SteinerMatching.Collapse

/-! Joining two matchings and accounting for both orientations of each edge. -/
noncomputable section
open Finset
namespace SteinerMatching
set_option maxHeartbeats 1000000
namespace Partner
variable {V W T : Type*}
def perm (σ : Partner V) : V ≃ V := ⟨σ.mate,σ.mate,σ.invol,σ.invol⟩
lemma sum_perm [Fintype V] (σ : Partner V) (f : V → ℝ) :
    ∑ i, f (σ.mate i) = ∑ i, f i := σ.perm.sum_comp f

def join (σ : Partner V) (τ : Partner W) : Partner (V ⊕ W) where
  mate := Sum.map σ.mate τ.mate
  invol := by rintro (i|j) <;> simp [σ.invol _,τ.invol _]
  ne := by rintro (i|j) <;> simp [σ.ne,τ.ne]

def aliasBy (σ : Partner V) (e : V ≃ W) : Partner W where
  mate w := e (σ.mate (e.symm w))
  invol := by intro w;simp [σ.invol _]
  ne w := by
    intro h
    apply σ.ne (e.symm w)
    simpa using congrArg e.symm h

lemma assemble [Fintype V] [Fintype W] [Fintype T] (D : T → T → ℝ)
    (e : V ⊕ W ≃ T) (σ : Partner V) (τ : Partner W) :
    ∃ m : Partner T, ∑ i, D i (m.mate i) =
      (∑ i, D (e (.inl i)) (e (.inl (σ.mate i)))) +
      ∑ j, D (e (.inr j)) (e (.inr (τ.mate j))) := by
  refine ⟨(σ.join τ).aliasBy e,?_⟩
  rw [← e.sum_comp (fun i => D i (((σ.join τ).aliasBy e).mate i)),Fintype.sum_sum_type]
  simp [aliasBy,join]
end Partner

namespace Dual
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable {S : Finset ι} {v : ι}

def rep (S : Finset ι) (v : ι) : Smaller S → ι
  | none => v
  | some i => i.val

def pack (S : Finset ι) (v : ι) : (S.erase v) ⊕ Smaller S → ι :=
  Sum.elim Subtype.val (rep S v)

lemma pack_bij (hv : v ∈ S) : Function.Bijective (pack S v) := by
  constructor
  · rintro (i|(_|i)) (j|(_|j)) h
    · exact congrArg Sum.inl (Subtype.ext h)
    · exact False.elim ((mem_erase.mp i.property).1 h)
    · exact False.elim (mem_compl.mp j.property ((show i.val=j.val from h) ▸ (mem_erase.mp i.property).2))
    · exact False.elim ((mem_erase.mp j.property).1 h.symm)
    · rfl
    · exact False.elim (mem_compl.mp j.property ((show v=j.val from h) ▸ hv))
    · exact False.elim (mem_compl.mp i.property ((show j.val=i.val from h.symm) ▸ (mem_erase.mp j.property).2))
    · exact False.elim (mem_compl.mp i.property ((show v=i.val from h.symm) ▸ hv))
    · exact congrArg Sum.inr (congrArg some (Subtype.ext h))
  intro x
  by_cases h : x∈S
  · by_cases hx : x=v
    · exact ⟨.inr none,hx.symm⟩
    exact ⟨.inl ⟨x,mem_erase.mpr ⟨hx,h⟩⟩,rfl⟩
  exact ⟨.inr (some ⟨x,mem_compl.mpr h⟩),rfl⟩

lemma combine (D : Matrix ι) (hv : v ∈ S) (σ : Partner (S.erase v))
    (τ : Partner (Smaller S)) :
    ∃ m : Partner ι, ∑ i, D i (m.mate i) =
      (∑ i : S.erase v, D i (σ.mate i)) +
      ∑ j, D (rep S v j) (rep S v (τ.mate j)) :=
  Partner.assemble D (Equiv.ofBijective _ (pack_bij hv)) σ τ

end Dual
end SteinerMatching
