import NullWindow.Separated

noncomputable section
namespace NullWindow
open Finset Function Module ExteriorSieve FactorialThreshold
open scoped Classical

variable {K V W : Type} [Field K] [AddCommGroup V] [Module K V]
  [AddCommGroup W] [Module K W] {k h r a d n : ℕ}


variable {s t : Finset (Submodule K V)} {A H T : Submodule K V}

def probe (k : ℕ) (x : V) : Alt K V (k+1) →ₗ[K] Alt K V k where
  toFun f := f.curryLeft x
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def axis (A : Submodule K V) (x : V) := A ⊔ Submodule.span K ({x} : Set V)

lemma probe_kernel (A : Submodule K V) (k : ℕ) (x : V) :
    strip A (k+1) ⊓ (probe (K := K) k x).ker = strip (axis A x) (k+1) := by
  ext f
  simp only [Submodule.mem_inf, in_strip, axis, sup_le_iff,
    Submodule.span_singleton_le_iff_mem,LinearMap.mem_ker]
  rfl

lemma probe_le (A : Submodule K V) (k : ℕ) (x : V) :
    (strip A (k+2)).map (probe (k+1) x) ≤ strip (axis A x) (k+1) := by
  rintro _ ⟨f,hf,rfl⟩
  apply in_strip.mpr
  rw [axis,sup_le_iff,Submodule.span_singleton_le_iff_mem]
  exact ⟨in_strip.mp (factor hf x),f.curryLeft_same x⟩

lemma probe_cost (s : Finset (Submodule K V)) (k : ℕ) (x : V) :
    (bands s (k+1)).map (probe k x) ≤ bands s k := by
  simp only [bands,Submodule.map_iSup]
  refine iSup_le fun H => iSup_le fun hH => le_iSup_of_le H (le_iSup_of_le hH ?_)
  rintro _ ⟨f,hf,rfl⟩
  exact factor hf x

lemma probe_zero {x : V} (hx : x ∈ A) (k : ℕ) :
    (strip A (k+1)).map (probe k x) = ⊥ := by
  apply bot_unique
  rintro _ ⟨f,hf,rfl⟩
  change f.curryLeft x = 0
  exact in_strip.mp hf hx

variable [FiniteDimensional K V]

lemma axis_dim {x : V} (hx : x ∉ A) :
    cod A = cod (axis A x) + 1 := by
  have h1 := Submodule.disjoint_span_singleton_of_notMem hx
  have h2 := A.finrank_sup_add_finrank_inf_eq (Submodule.span K ({x} : Set V))
  have hn : x ≠ 0 := fun e => hx (e ▸ A.zero_mem)
  rw [h1.eq_bot, finrank_bot, finrank_span_singleton hn] at h2
  have h3 := cod_add A
  unfold axis
  have h4 := cod_add (A ⊔ Submodule.span K ({x} : Set V))
  omega

lemma probe_exact {x : V} (hx : x ∉ A) (k : ℕ) :
    (strip A (k+2)).map (probe (k+1) x) = strip (axis A x) (k+1) := by
  apply Submodule.eq_of_le_of_finrank_eq (probe_le A k x)
  have h1 := image_cost (probe (k+1) x) (strip A (k+2))
  rw [probe_kernel,rank_strip,rank_strip,axis_dim hx,Nat.choose_succ_succ] at h1
  rw [rank_strip]
  exact Nat.add_right_cancel h1


end NullWindow
end
