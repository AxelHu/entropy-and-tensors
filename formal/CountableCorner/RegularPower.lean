import CountableCorner.Detector
import CountableCorner.Trace

/-! Countably presented corners force stabilization of every power chain. -/
namespace CountableCorner
open LayerCriterion Submodule
noncomputable section
variable {R : Type*} [CommRing R]

def RegularPowers (R : Type*) [CommRing R] : Prop := ∀ p : R, ∃ n : ℕ, p^(n+1) ∣ p^n

namespace Power
variable {p : R} {U : Form p}

lemma score_small (h : Both (q (rows p)) U) (b : Bool) (n : ℕ) :
    ∃ r : R, lin p b (z U n) = aMap p (p * r) := by
  obtain ⟨x,hx⟩ := (rel (rows p)).mkQ_surjective (z U n)
  obtain ⟨m,hm⟩ := finite_read p b x
  obtain ⟨k,hk,o⟩ := large b m
  have t := clears p k (z U (n+(k+1)))
  rw [←multiple h,←hx] at t
  have z0 : Submodule.Quotient.mk (p := cap p k) (watchMap p k x) = 0 := t
  rw [Submodule.Quotient.mk_eq_zero,cap,Ideal.mem_span_singleton] at z0
  obtain ⟨r,hr⟩ := z0
  refine ⟨r,?_⟩
  have e := hm k hk o
  rw [hr,pow_succ,mul_assoc,map_mul] at e
  rw [map_pow] at e
  rw [←hx]
  exact ((IsLocalization.Away.algebraMap_isUnit (S := S p) p).pow k).mul_left_cancel e

abbrev start (R : Type*) [CommRing R] := PT (e R false 0) (e R true 0)

def J (p : R) := Submodule.span R ({aMap p p} : Set (S p))

theorem block (p : R) (b d : Bool) :
    Block (q (rows p)) (lin p b) (lin p d) (start R) (J p) := by
  intro U h i
  change lin p b (eval U _ _) * lin p d (v _ i) ∈ _
  rw [lin_at,score]
  split
  · have e := multiple h 0 i.2
    simp only [zero_add] at e
    obtain ⟨r,hr⟩ := score_small h b i.2
    apply Submodule.mem_span_singleton.mpr
    refine ⟨r,?_⟩
    rw [show eval U (CountableCorner.Power.e R false 0) (CountableCorner.Power.e R true 0) =
         p^i.2 • z U i.2 from by simpa [z] using e,
       map_smul,hr,Algebra.smul_def,Algebra.smul_def]
    change aMap p r * _ = aMap p (p^i.2) * aMap p (p*r) * _
    rw [map_mul,mul_right_comm, pair,one_mul,mul_comm]
  rw [mul_zero]
  exact (J p).zero_mem

theorem stops (h : SplitImage (fun _ : Bool => q (rows p))) :
    ∃ n : ℕ, p^(n+1) ∣ p^n := by
  have z := necessary _ _ _ h (block p false true) (block p true false)
  change lin p false (v (rows p) (false,0)) * lin p true (v (rows p) (true,0)) ∈ _ at z
  simp only [lin_at,score,if_true,pow_zero,mul_one,J,Submodule.mem_span_singleton] at z
  obtain ⟨r,hr⟩ := z
  rw [Algebra.smul_def] at hr
  have e : aMap p (r*p) = aMap p 1 := by rw [map_mul,map_one];exact hr
  obtain ⟨⟨c,n,rfl⟩,hc⟩ := (IsLocalization.eq_iff_exists (Submonoid.powers p) (S p)).mp e
  change p^n * (r*p) = p^n * 1 at hc
  exact ⟨n,r,by rw [pow_succ,mul_assoc,mul_comm p r,hc,mul_one]⟩

end Power
end
end CountableCorner
