import CountableCorner.Germ
import CountableCorner.Overlap

/-! Reading an ideal from the first power it contains at a stalk. -/
namespace CountableCorner
open Submodule Finset
noncomputable section
universe u
variable {R : Type u} [CommRing R] {e : R}

open LayerCriterion Cardinal
variable {m I J : Ideal R} {p : R}

def Belongs (m I : Ideal R) (x : R) := ∃ s ∉ m, s*x ∈ I

lemma belongs_all {x : R} (h : ∀ m : Ideal R, m.IsMaximal → Belongs m I x) : x ∈ I := by
  have a : overlap I x = ⊤ := by
    by_contra z
    obtain ⟨m,hm,v⟩ := Ideal.exists_le_maximal _ z
    obtain ⟨s,ns,k⟩ := h m hm
    exact ns (v k)
  simpa only [overlap_mem,one_smul] using (show (1:R) ∈ overlap I x by rw [a];trivial)

lemma zero_all {x : R} (h : ∀ m : Ideal R, m.IsMaximal → GermZero m x) : x = 0 := by
  exact Submodule.mem_bot R |>.mp (belongs_all (I := ⊥) h)

lemma Belongs.lift {x y : R} (h : Belongs m I x) (hm : m.IsPrime) (d : Div m x y) :
    Belongs m I y := by
  obtain ⟨s,ns,k⟩ := h
  obtain ⟨t,nt,z,v⟩ := d
  exact ⟨s*t,hm.mul_notMem ns nt,by rw [mul_assoc,v,←mul_assoc];exact I.mul_mem_right _ k⟩

structure OrderAt (m : Ideal R) (p : R) : Prop where
  prime : m.IsPrime
  covers : ∀ r ∈ m, Div m p r
  dies : ∃ n : ℕ, GermZero m (p^n)

namespace OrderAt
variable (h : OrderAt m p) (U : Ideal R)
include h

lemma has_level : ∃ n : ℕ, Belongs m U (p^n) := by
  obtain ⟨n,s,ns,k⟩ := h.dies
  exact ⟨n,s,ns,by rw [k];exact U.zero_mem⟩

open scoped Classical
noncomputable def level : ℕ := Nat.find (h.has_level U)

lemma member : Belongs m U (p^(h.level U)) := Nat.find_spec (h.has_level U)

lemma least {n : ℕ} (u : Belongs m U (p^n)) : h.level U ≤ n :=
  Nat.find_min' (h.has_level U) u

lemma divides {x : R} (k : x ∈ U) : Div m (p^(h.level U)) x := by
  cases l : h.level U with
  | zero => exact ⟨1,h.prime.one_notMem,by simp⟩
  | succ n =>
    refine (compare_powers h.prime h.covers x n).resolve_right (fun u => ?_)
    have hx : Belongs m U x := ⟨1,h.prime.one_notMem,by simpa using k⟩
    have t := h.least U (hx.lift h.prime u)
    omega

lemma read {x : R} (k : x ∈ U) (v : h.level J ≤ h.level U) : Belongs m J x :=
  (h.member J).lift h.prime (by
    obtain ⟨s,ns,l⟩ := h.divides U k
    exact ⟨s,ns,dvd_trans (pow_dvd_pow _ v) l⟩)

omit U in
lemma arithmetic : ChainAt m := by
  intro x y
  let X := Ideal.span ({x} : Set R)
  let Y := Ideal.span ({y} : Set R)
  rcases le_total (h.level X) (h.level Y) with l|l
  · obtain ⟨s,ns,v⟩ := h.read Y (Ideal.subset_span (Set.mem_singleton y)) l
    exact .inl ⟨s,ns,Ideal.mem_span_singleton.mp v⟩
  obtain ⟨s,ns,v⟩ := h.read X (Ideal.subset_span (Set.mem_singleton x)) l
  exact .inr ⟨s,ns,Ideal.mem_span_singleton.mp v⟩
end OrderAt
end
end CountableCorner
