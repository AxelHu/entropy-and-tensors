import ExteriorEntropy.Link

noncomputable section
namespace ExteriorEntropy
open Finset Function Module ExteriorSieve FactorialThreshold NullWindow
open scoped Classical

variable {K V W : Type} [Field K] [AddCommGroup V] [Module K V]
  [AddCommGroup W] [Module K W] {k h r a d n : ℕ}

variable {s t l : Finset (Submodule K V)} {A S T H U : Submodule K V}

variable [FiniteDimensional K V]

def hidden (S : Submodule K V) (t : Finset (Submodule K V)) (k : ℕ) :=
  bands t k ⊓ (pull S.subtype k).ker

lemma flag_step (ht : IsCompl S T) (he : ∀ H ∈ t, H ≤ S)
    (hu : U ≤ T) {x : V} (hx : x ∈ T) (hn : x ∉ U) (k : ℕ) :
    bands (reduced S t) (k+1) ≤
      (((hidden S t (k+2) ⊓ strip U (k+2)).map (probe (k+1) x)).map
        (pull S.subtype (k+1))) := by
  refine iSup_le fun B => iSup_le fun hb => ?_
  obtain ⟨H,hH,rfl⟩ := mem_image.mp hb
  exact (lift_slice ht (he H hH) hu hx hn k).trans
    (Submodule.map_mono (Submodule.map_mono (inf_le_inf_right _
      (inf_le_inf_right _ (le_iSup_of_le H (le_iSup_of_le hH le_rfl))))))

lemma flag_sum (ht : IsCompl S T) (he : ∀ H ∈ t, H ≤ S)
    (hu : U ≤ T) (hd : cod T + d ≤ cod U) (k : ℕ) :
    d * volume (reduced S t) (k+1) ≤
      finrank K ↥(hidden S t (k+2) ⊓ strip U (k+2)) := by
  induction d generalizing U with
  | zero => simp
  | succ d ih =>
    have hex : ∃ x ∈ T, x ∉ U := by
      by_contra! h
      have := cod_antitone (show T ≤ U from fun x hx => h x hx)
      omega
    obtain ⟨x,hx,hn⟩ := hex
    have hU : axis U x ≤ T := sup_le hu ((Submodule.span_singleton_le_iff_mem ..).mpr hx)
    have hd' := axis_dim hn
    have h1 := ih hU (by omega)
    have h2 := image_cost (probe (k+1) x) (hidden S t (k+2) ⊓ strip U (k+2))
    rw [inf_assoc,probe_kernel] at h2
    have h3 := (Submodule.finrank_mono (flag_step ht he hu hx hn k)).trans
      (Submodule.finrank_map_le _ _)
    rw [Nat.succ_mul]
    exact (Nat.add_le_add h1 h3).trans (by rw [add_comm]; exact h2.le)

/-- Projecting through u directions loses at least u copies of the
whole link rank in the next lower exterior degree. -/
theorem hidden_link (he : ∀ H ∈ t, H ≤ S) (k : ℕ) :
    cod S * volume (reduced S t) (k+1) ≤ finrank K (hidden S t (k+2)) := by
  obtain ⟨T,ht⟩ := S.exists_isCompl
  have hm : cod T + cod S ≤ cod (⊥ : Submodule K V) := by
    have hc := cod_lattice S T
    rw [ht.inf_eq_bot,ht.sup_eq_top] at hc
    have ht' : cod (⊤ : Submodule K V) = 0 := by simpa using cod_add (⊤ : Submodule K V)
    omega
  exact (flag_sum ht he bot_le hm k).trans (Submodule.finrank_mono inf_le_left)


end ExteriorEntropy
end
