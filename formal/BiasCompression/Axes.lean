import BiasCompression.CyclicLift

/-! A subgroup of small index contains all but few cyclic axes,
after replacing the axes; it need not be simultaneously diagonal. -/
namespace BiasCompression
open Finset Submodule
noncomputable section
variable {X Y : Type*} [AddCommGroup X] [AddCommGroup Y]

structure Axis (X : Type*) [AddCommGroup X] where
  n : ℕ
  prime : IsPrimePow n
  coord : X →ₗ[ℤ] ZMod n
  gen : X
  kill : n • gen = 0

def Axis.proj (a : Axis X) : X →ₗ[ℤ] X := (sectionOf a.gen a.kill).comp a.coord

lemma Axis.form (a : Axis X) (x : X) :
    a.proj x = (a.coord x).val • a.gen := by
  haveI : NeZero a.n := ⟨by have := a.prime.one_lt; omega⟩
  rw [Axis.proj,LinearMap.comp_apply, ← sectionOf_nat a.gen a.kill, ZMod.natCast_zmod_val]

def Axis.pull (a : Axis Y) (j : Y →ₗ[ℤ] X) (p : X →ₗ[ℤ] Y) : Axis X :=
  ⟨a.n, a.prime, a.coord.comp p, j a.gen, by rw [← map_nsmul, a.kill, map_zero]⟩

def axes (l : List (Axis X)) (x : X) := (l.map fun a => a.proj x).sum

lemma pull_axes (l : List (Axis Y)) (j : Y →ₗ[ℤ] X) (p : X →ₗ[ℤ] Y) (x : X) :
    axes (l.map fun a => a.pull j p) x = j (axes l (p x)) := by
  induction l with
  | nil => simp [axes]
  | cons a l ih =>
    simp only [axes,List.map_cons,List.sum_cons,map_add] at *
    rw [ih,Axis.form,Axis.form,map_nsmul]
    rfl

lemma index_gap [Finite X] (H : Submodule ℤ X) (h : H ≠ ⊤) :
    vol H + Real.log 2 ≤ vol X := by
  haveI : Nontrivial (X ⧸ H) := Submodule.Quotient.nontrivial_iff.mpr h
  haveI : Finite (X ⧸ H) := Finite.of_surjective _ H.mkQ_surjective
  letI := Fintype.ofFinite (X ⧸ H)
  have hc : 2 ≤ Nat.card (X ⧸ H) := by
    rw [Nat.card_eq_fintype_card]
    exact Fintype.one_lt_card
  unfold vol
  rw [H.card_eq_card_quotient_mul_card,Nat.cast_mul,Real.log_mul (pos _).ne' (pos _).ne']
  exact add_le_add le_rfl (Real.log_le_log (by norm_num) (by exact_mod_cast hc))

lemma factor_cost [Finite X] {n : ℕ} [NeZero n] (π : X →ₗ[ℤ] ZMod n)
    (h : Function.Surjective π) (H : Submodule ℤ X) :
    vol X - vol H = vol π.ker - vol (H.comap π.ker.subtype) +
      (vol (ZMod n) - vol (H.map π)) := by
  have h₁ := split π
  rw [LinearMap.range_eq_top.mpr h,vol_top] at h₁
  have h₂ := restrict π H
  rw [vol_congr (Submodule.equivMapOfInjective π.ker.subtype π.ker.subtype_injective
    (H.comap π.ker.subtype)).toEquiv, Submodule.map_comap_subtype, inf_comm]
  linarith

lemma mark_axes_aux (m : ℕ) : ∀ (X : Type*) [AddCommGroup X] [Finite X],
    Nat.card X ≤ m → ∀ H : Submodule ℤ X, ∃ (P : X →ₗ[ℤ] X) (s : List (Axis X)),
      (∀ x, P x ∈ H) ∧ (∀ x, x = P x + axes s x) ∧
      (s.length : ℝ) * Real.log 2 ≤ vol X - vol H := by
  induction m using Nat.strong_induction_on with
  | h m ih =>
    intro X _ _ hm H
    by_cases ht : H = ⊤
    · subst H
      exact ⟨.id, [], by simp,by simp [axes],by rw [vol_top]; simp⟩
    haveI : Nontrivial X := by
      by_contra! h
      apply ht
      exact top_unique fun x _ => Subsingleton.elim (0:X) x ▸ H.zero_mem
    obtain ⟨n, hn, π, sur, step⟩ := pivot (X:=X)
    haveI : NeZero n := ⟨by have := hn.one_lt; omega⟩
    let K := π.ker
    let J := H.comap K.subtype
    have hk : Nat.card K < Nat.card X := by
      have hs := split π
      rw [LinearMap.range_eq_top.mpr sur,vol_top,show vol (ZMod n) = Real.log n from by
        rw [vol,Nat.card_zmod]] at hs
      have hp : 0 < Real.log n := Real.log_pos (by exact_mod_cast hn.one_lt)
      by_contra! h
      have hv : vol X ≤ vol K := Real.log_le_log (pos _) (by exact_mod_cast h)
      change vol X ≤ vol π.ker at hv
      linarith
    obtain ⟨P,s,ph,decomp,cost⟩ := ih (Nat.card K) (hk.trans_le hm) K le_rfl J
    have eq := factor_cost π sur H
    change vol X - vol H = vol K - vol J + _ at eq
    have prep : ∃ e : X, π e = 1 ∧ n • e = 0 ∧ (H.map π = ⊤ → e ∈ H) := by
      by_cases hf : H.map π = ⊤
      · obtain ⟨x,hx,hπ⟩ := Submodule.mem_map.mp (show 1 ∈ H.map π from hf.symm ▸ mem_top)
        obtain ⟨t,ht₁,ht₂⟩ := step x hπ
        exact ⟨_,ht₁,ht₂,fun _ => H.toAddSubgroup.nsmul_mem hx _⟩
      · obtain ⟨x,hx⟩ := sur 1
        obtain ⟨t,ht₁,ht₂⟩ := step x hx
        exact ⟨_,ht₁,ht₂,fun h => False.elim (hf h)⟩
    obtain ⟨e,he,hne,hkeep⟩ := prep
    let a : Axis X := ⟨n,hn,π,e,hne⟩
    let p : X →ₗ[ℤ] K := (LinearMap.id - a.proj).codRestrict K (by
      intro x
      change π (x - sectionOf e hne (π x)) = 0
      rw [map_sub,sec π e hne he,sub_self])
    let Q := K.subtype.comp (P.comp p)
    let t := s.map (fun b => b.pull K.subtype p)
    have QH (x : X) : Q x ∈ H := ph (p x)
    have hx (x : X) : x = Q x + axes t x + a.proj x := by
      have d := congrArg K.subtype (decomp (p x))
      rw [map_add] at d
      rw [show axes t x = K.subtype (axes s (p x)) from pull_axes _ _ _ _]
      change x = K.subtype (P (p x)) + _ + _
      rw [← d]
      exact (sub_add_cancel x (a.proj x)).symm
    by_cases h : H.map π = ⊤
    · refine ⟨Q + a.proj, t, ?_, ?_, ?_⟩
      · intro x
        rw [LinearMap.add_apply,Axis.form]
        exact H.add_mem (QH x) (H.toAddSubgroup.nsmul_mem (hkeep h) _)
      · intro x
        rw [LinearMap.add_apply, add_right_comm]
        exact hx x
      · rw [eq,h,vol_top,sub_self,add_zero]
        simpa [t] using cost
    · refine ⟨Q, a::t, QH, ?_, ?_⟩
      · intro x
        change x = Q x + (a.proj x + axes t x)
        rw [add_comm (a.proj x),← add_assoc]
        exact hx x
      · simp only [List.length_cons, t, List.length_map,Nat.cast_add,Nat.cast_one]
        linarith [index_gap (H.map π) h]

theorem mark_axes [Finite X] (H : Submodule ℤ X) :
    ∃ (P : X →ₗ[ℤ] X) (s : List (Axis X)), (∀ x, P x ∈ H) ∧
      (∀ x, x = P x + axes s x) ∧ (s.length : ℝ) * Real.log 2 ≤ vol X - vol H :=
  mark_axes_aux (Nat.card X) X le_rfl H

#print axioms mark_axes

end
end BiasCompression
