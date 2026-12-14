import TwinFiltration.Index

/-! Taking an ultralimit does not enlarge a finite index bound.
Subgroups in the net may be defined only on fragments of the source. -/
namespace TwinFiltration.Tensor
open LayerPacking Submodule Filter Function
open LayerCriterion BiasCompression
noncomputable section
universe w v j
variable {A B : Type*} [AddCommGroup A] [AddCommGroup B] {U : Submodule ℤ A}
  {c : ℝ}

variable {S : Type*} {G : S → Submodule ℤ A} (F : Ultrafilter S)
  (D : ∀ s : S, Submodule ℤ (G s))

def localPart (G : Submodule ℤ A) (D : Submodule ℤ G) := D.map G.subtype

lemma local_iff {H : Submodule ℤ A} {E : Submodule ℤ H} (x : H) :
    x.val ∈ localPart H E ↔ x ∈ E := by
  constructor
  · rintro ⟨y,hy,e⟩
    rwa [← (show y = x from Subtype.ext e)]
  exact fun h => ⟨x,h,rfl⟩

def limit : Submodule ℤ A where
  carrier := {x | ∀ᶠ s in (F : Filter S), x ∈ localPart (G s) (D s)}
  zero_mem' := Eventually.of_forall fun _ => zero_mem _
  add_mem' h₁ h₂ := by
    change ∀ᶠ s in (F : Filter S), _ at h₁ h₂ ⊢
    filter_upwards [h₁,h₂] with s a b using (localPart (G s) (D s)).add_mem a b
  smul_mem' r x hx := by
    change ∀ᶠ s in (F : Filter S), _ at hx ⊢
    filter_upwards [hx] with s h using (localPart (G s) (D s)).smul_mem r h

lemma limit_le (h : ∀ s, D s ≤ U.comap (G s).subtype) : limit F D ≤ U := by
  intro x hx
  change ∀ᶠ s in (F : Filter S), x ∈ localPart (G s) (D s) at hx
  obtain ⟨s,y,hy,rfl⟩ := hx.exists
  exact h s hy

lemma limit_sized (large : ∀ x : A, ∀ᶠ s in (F : Filter S), x ∈ G s)
    (h : ∀ s, Sized (D s) c) : Sized (limit F D) c := by
  intro n hn f hf
  have u : ∀ᶠ s in (F : Filter S), ∀ i j, f i - f j ∈ localPart (G s) (D s) → i = j := by
    refine eventually_all.mpr fun i => eventually_all.mpr fun j => ?_
    by_cases e : i = j
    · exact Eventually.of_forall (fun _ _ => e)
    have q : ¬ ∀ᶠ s in (F : Filter S), f i - f j ∈ localPart (G s) (D s) :=
      fun b => e (hf _ _ b)
    exact (Ultrafilter.eventually_not.mpr q).mono fun _ g b => (g b).elim
  have v : ∀ᶠ s in (F : Filter S), ∀ i, f i ∈ G s := eventually_all.mpr fun i => large (f i)
  obtain ⟨s,e,g⟩ := (u.and v).exists
  exact h s hn (fun i => ⟨f i,g i⟩) (fun i j t => e i j ((local_iff _).mpr t))

end
end TwinFiltration.Tensor
