import WeakEmbeddings.Segment
import AffineEmbeddings.Block
import Mathlib.Analysis.Real.Cardinality

/-! A segment accommodates a binary system avoiding every allowed ratio. -/

noncomputable section
namespace WeakEmbeddings
open Finset
open scoped Classical

open AffineEmbeddings

variable {F A : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {ψ : A → Sim F} {Y : Set F}

lemma escape [Fintype A] (ψ : A → Sim F) :
    ∃ r : ℝ, 0 < r ∧ r < 1/2 ∧
      ∀ n : ℕ, 0 < n → ∀ v : List A, r^n ≠ (word ψ v).r := by
  let z : ℕ × List A → ℝ := fun v => Real.exp ((Real.log (word ψ v.2).r) / v.1)
  by_contra! h
  have hh : Set.Ioo (0:ℝ) (1/2) ⊆ Set.range z := by
    intro r hr
    obtain ⟨n,hn,v,hv⟩ := h r hr.1 hr.2
    refine ⟨(n,v),?_⟩
    change Real.exp (Real.log (word ψ v).r/n) = r
    rw [← hv, Real.log_pow,mul_div_cancel_left₀ _ (Nat.cast_ne_zero.mpr hn.ne'),Real.exp_log hr.1]
  have hu := Cardinal.Real.Ioo_countable_iff.mp ((Set.countable_range z).mono hh)
  norm_num at hu

lemma segment_obstruction [Fintype A] (h : ¬NoSegment Y) (ψ : A → Sim F) :
    ∃ (φ : Bool → Sim ℝ) (X : Set ℝ) (f : Emb ℝ F),
      Attr φ X ∧ Set.MapsTo (ev f) X Y ∧ (∃ x ∈ X, ∃ y ∈ X, ev f x ≠ ev f y) ∧
      ∀ n : ℕ, 0 < n → ∀ v : List A, (φ false).r^n ≠ (word ψ v).r := by
  rw [NoSegment] at h
  push Not at h
  obtain ⟨x,a,ha,hs⟩ := h
  obtain ⟨r,hr,hl,hh⟩ := escape ψ
  let φ : Bool → Sim ℝ :=
    fun i => ⟨r,hr,LinearIsometryEquiv.refl ℝ ℝ,if i then 1-r else 0⟩
  let f : Emb ℝ F := ((ContinuousLinearMap.id ℝ ℝ).smulRight a,x)
  have hv : ∀ y ∈ Set.Icc (0:ℝ) 1, (φ false).act y ≤ r ∧ 1-r ≤ (φ true).act y ∧
      (φ false).act y ∈ Set.Icc (0:ℝ) 1 ∧ (φ true).act y ∈ Set.Icc (0:ℝ) 1 := by
    intro y hy
    have h₁ := mul_nonneg hr.le hy.1
    have h₂ := mul_le_of_le_one_right hr.le hy.2
    simp [φ,Sim.act]
    exact ⟨h₂,h₁,⟨h₁,by linarith⟩,by constructor <;> linarith⟩
  have hm : ∀ i, Set.MapsTo (φ i).act (Set.Icc 0 1) (Set.Icc 0 1) := by
    intro i y hy
    cases i
    · exact (hv _ hy).2.2.1
    · exact (hv _ hy).2.2.2
  obtain ⟨X,hX,hattr⟩ := subattractor isCompact_Icc (Set.nonempty_Icc.mpr zero_le_one)
    (fun _ => show r < 1 by linarith) hm
  obtain ⟨y,hy⟩ := hattr.ne
  refine ⟨φ,X,f,hattr,fun z hz => hs z (hX hz).1 (hX hz).2,
    ⟨_,hattr.maps false hy,_,hattr.maps true hy,?_⟩,hh⟩
  change x + (φ false).act y • a ≠ x + (φ true).act y • a
  intro he
  have eq := smul_left_injective ℝ ha (add_left_cancel he)
  linarith [(hv _ (hX hy)).1,(hv _ (hX hy)).2.1]

end WeakEmbeddings
