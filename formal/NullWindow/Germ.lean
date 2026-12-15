import NullWindow.SplitLine

noncomputable section
namespace NullWindow
open Finset Function Module ExteriorSieve FactorialThreshold
open scoped Classical

variable {K V W : Type} [Field K] [AddCommGroup V] [Module K V]
  [AddCommGroup W] [Module K W] {k h r a d n : ℕ}


variable {s t : Finset (Submodule K V)} {A H T : Submodule K V}

/-- At least k entries from the given piece in degree k+1, dually:
one contraction in H lands in the pure slice attached to H. -/
def germ (H : Submodule K V) (k : ℕ) : Submodule K (Alt K V (k+1)) :=
  ⨅ x ∈ H, (strip H k).comap (probe k x)

lemma germ_mem {f : Alt K V (k+1)} :
    f ∈ germ H k ↔ ∀ x ∈ H, f.curryLeft x ∈ strip H k := by
  simp only [germ, Submodule.mem_iInf,Submodule.mem_comap]
  rfl

lemma pure (H : Submodule K V) (k : ℕ) : strip H (k+1) ≤ germ H k :=
  fun _ hf => germ_mem.mpr fun _ _ => factor hf _

lemma inside_germ {B : Submodule K V} {x : V} (hB : H ≤ axis B x) (k : ℕ) :
    strip B (k+2) ≤ germ H (k+1) := by
  intro f hf
  apply germ_mem.mpr
  intro y hy
  obtain ⟨b,hb,u,hu,rfl⟩ := Submodule.mem_sup.mp (hB hy)
  obtain ⟨a,rfl⟩ := Submodule.mem_span_singleton.mp hu
  rw [map_add,LinearMap.mem_ker.mp (in_strip.mp hf hb),zero_add,map_smul]
  exact (strip H (k+1)).smul_mem _
    (below hB k (probe_le B k x ⟨f,hf,rfl⟩))

variable [FiniteDimensional K V]

lemma germ_probe {x : V} (hx : x ∈ H) (ha : x ∉ A) (k : ℕ) :
    strip (A ⊔ H) (k+1) ≤
      (strip A (k+2) ⊓ germ H (k+1)).map (probe (k+1) x) := by
  obtain ⟨B,hB,hn,he⟩ := split_line (le_sup_left : A ≤ A ⊔ H)
    (show x ∈ A ⊔ H from (le_sup_right : H ≤ A ⊔ H) hx) ha
  rw [←he,←probe_exact hn]
  exact Submodule.map_mono
    (le_inf (below hB (k+1)) (inside_germ (he.symm ▸ le_sup_right) k))

/-- Amount charged in the mixed part of a single site relative to the
ambient span already present in its cluster. -/
theorem germ_growth (A H T : Submodule K V) (ht : T ≤ H) (k : ℕ) :
    (cod A-cod (A ⊔ T)) * (cod (A ⊔ H)).choose (k+1) ≤
      residue (strip T (k+2)) (strip A (k+2) ⊓ germ H (k+1)) := by
  suffices ∀ d, cod (A ⊔ T) + d ≤ cod A →
      d * (cod (A ⊔ H)).choose (k+1) ≤
      residue (strip T (k+2)) (strip A (k+2) ⊓ germ H (k+1)) from
    this _ (by have := cod_antitone (le_sup_left : A ≤ A ⊔ T);omega)
  intro d
  induction d generalizing A with
  | zero => simp
  | succ d ih =>
    intro he
    have hex : ∃ x ∈ T, x ∉ A := by
      by_contra! hh
      rw [sup_eq_left.mpr (show T ≤ A from fun x hx => hh x hx)] at he
      omega
    obtain ⟨x,hx,hxA⟩ := hex
    have hac : A ≤ axis A x := le_sup_left
    have htx : axis A x ≤ A ⊔ T :=
      sup_le_sup_left ((Submodule.span_singleton_le_iff_mem ..).mpr hx) _
    have hsat : axis A x ⊔ T = A ⊔ T :=
      le_antisymm (sup_le htx le_sup_right) (sup_le_sup_right hac _)
    have hsah : axis A x ⊔ H = A ⊔ H :=
      le_antisymm (sup_le (htx.trans (sup_le_sup_left ht _)) le_sup_right)
        (sup_le_sup_right hac _)
    have hax := axis_dim hxA
    have hst := res_slice (strip T (k+2)) (strip A (k+2) ⊓ germ H (k+1)) _
      (probe_zero hx (k+1)).le
    rw [inf_right_comm,probe_kernel] at hst
    have h1 := res_le ⊥ (germ_probe (ht hx) hxA k)
    unfold residue at h1
    rw [inf_bot_eq,finrank_bot,Nat.sub_zero,rank_strip] at h1
    have h2 := ih (axis A x) (by rw [hsat];omega)
    rw [hsah] at h2
    rw [Nat.succ_mul]
    exact (Nat.add_le_add h2 h1).trans hst


end NullWindow
end
