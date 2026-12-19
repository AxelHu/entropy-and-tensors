import PrefixColours.Holes
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.LinearIndependent.Lemmas
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.Tactic

/-! The linear and counting steps of the sparse quotient obstruction. -/

noncomputable section
open Finset Module Function

namespace PrefixColours.Bilinear

section Loss

variable {F I W T : Type*} [Field F] [Fintype I]
  [AddCommGroup W] [Module F W] [FiniteDimensional F W]
  [AddCommGroup T] [Module F T] [FiniteDimensional F T]

omit [FiniteDimensional F T] in
/-- For any sublist of an independent row or column, the deficit
between its size and the dimension of its projected span is at
most the dimension of the quotient kernel. -/
theorem projected_deficit (v : I→W) (hv : LinearIndependent F v)
    (q : W→ₗ[F] T) (S : Finset T) (hs : ∀ i,q (v i) ∈ Submodule.span F (↑S:Set T)) :
    Fintype.card I ≤ S.card + finrank F q.ker := by
  classical
  let f := Fintype.linearCombination F v
  have inj : Injective f := linearIndependent_iff_injective_fintypeLinearCombination.mp hv
  let g := q.comp f
  let t : g.ker→ₗ[F] q.ker := (f.comp g.ker.subtype).codRestrict q.ker fun x => x.property
  have ti : Injective t := by
    intro x y h
    exact Subtype.ext (inj (congrArg (fun z : q.ker => z.val) h))
  have hk := LinearMap.finrank_le_finrank_of_injective ti
  have incl : g.range ≤ Submodule.span F (↑S:Set T) := by
    rintro y ⟨x,rfl⟩
    change q (∑ i,x i • v i)∈_
    simp only [map_sum,map_smul]
    exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (hs i)
  have hr := (Submodule.finrank_mono incl).trans (finrank_span_finset_le_card S)
  have decomp := g.finrank_range_add_finrank_ker
  rw [finrank_pi] at decomp
  omega

omit [Fintype I] [FiniteDimensional F W] in
/-- In a fixed row, nonsingularity makes all products of a linearly
independent sublist independent before the quotient. -/
theorem row_independent {V : Type*} [AddCommGroup V] [Module F V]
    (B : V→ₗ[F] V→ₗ[F] W) (ns : ∀ x y,B x y=0 → x=0 ∨ y=0)
    (a : V) (ha : a≠0) (v : I→V) (hv : LinearIndependent F v) :
    LinearIndependent F (fun i => B a (v i)) := by
  have inj : Injective (B a) :=
    (injective_iff_map_eq_zero _).mpr (fun v h => (ns a v h).resolve_left ha)
  exact hv.map' _ (LinearMap.ker_eq_bot.mpr inj)

end Loss


section Prune

variable {E J M : Type*} [DecidableEq E] [DecidableEq J] [DecidableEq M]

private theorem representatives {K : Type*} [DecidableEq K] (S : Finset E) (key : E→K) :
    ∃ T ⊆ S, Set.InjOn key (↑T:Set E) ∧ T.image key=S.image key := by
  classical
  induction S using Finset.induction_on with
  | empty => exact ⟨∅,Subset.rfl,by simp, rfl⟩
  | insert x S xS ih =>
    obtain ⟨T,ts,inj,im⟩ := ih
    by_cases mem : key x∈S.image key
    · refine ⟨T,ts.trans (subset_insert _ _),inj,?_⟩
      rw [image_insert,insert_eq_of_mem mem,im]
    · refine ⟨insert x T,insert_subset_insert _ ts,?_,?_⟩
      · intro a ha b hb eq
        change a∈insert x T at ha
        change b∈insert x T at hb
        have aa : a=x ∨ a∈T := mem_insert.mp ha
        have bb : b=x ∨ b∈T := mem_insert.mp hb
        rcases aa with ax|atT
        · rcases bb with bx|btT
          · exact ax.trans bx.symm
          · have h := congrArg key ax
            exact (mem ((h.symm.trans eq).symm ▸ mem_image_of_mem key (ts btT))).elim
        · rcases bb with bx|btT
          · have h := congrArg key bx
            exact (mem ((eq.trans h) ▸ mem_image_of_mem key (ts atT))).elim
          · exact inj atT btT eq
      · rw [image_insert,image_insert,im]

/-- Keep one nonzero-axis entry per line and label. The deficit
budget is uniform for the exact sublist presented to this pass. -/
theorem prune_lines (S : Finset E) (line : E→M) (label : E→Option J)
    (L : Finset M) (e : ℕ) (valid : ∀ x∈S,line x∈L)
    (cap : ∀ i∈L,(S.filter (fun x => line x=i)).card ≤
      (((S.filter (fun x => line x=i)).image label).erase none).card+e) :
    ∃ T ⊆ S, (∀ x∈T,label x≠none) ∧
      Set.InjOn (fun x => (line x,label x)) (↑T:Set E) ∧ S.card≤T.card+L.card*e := by
  let S' := S.filter fun x => label x≠none
  let key := fun x => (line x,label x)
  obtain ⟨T,sub,inj,im⟩ := representatives S' key
  have ts : T⊆S := sub.trans (filter_subset _ _)
  refine ⟨T,ts,fun x hx => (mem_filter.mp (sub hx)).2,inj,?_⟩
  let row (U : Finset E) (i : M) := U.filter (fun x => line x=i)
  have hi (i : M) : (row T i).image label = ((row S i).image label).erase none := by
    ext c
    constructor
    · rintro hc
      obtain ⟨x,hx,rfl⟩ := mem_image.mp hc
      obtain ⟨tx,xi⟩ := mem_filter.mp hx
      exact mem_erase.mpr ⟨(mem_filter.mp (sub tx)).2,
        mem_image.mpr ⟨x,mem_filter.mpr ⟨ts tx,xi⟩,rfl⟩⟩
    · intro hc
      obtain ⟨ne,hc⟩ := mem_erase.mp hc
      obtain ⟨x,hx,xl⟩ := mem_image.mp hc
      obtain ⟨sx,xi⟩ := mem_filter.mp hx
      have xs : x∈S' := mem_filter.mpr ⟨sx,fun hn => ne (xl ▸ hn)⟩
      have inT : key x∈T.image key := im.symm ▸ mem_image_of_mem key xs
      obtain ⟨y,yt,ky⟩ := mem_image.mp inT
      exact mem_image.mpr ⟨y,mem_filter.mpr ⟨yt,(congrArg Prod.fst ky).trans xi⟩,
        (congrArg Prod.snd ky).trans xl⟩
  have rowinj (i : M) : Set.InjOn label (↑(row T i):Set E) := by
    intro x hx y hy q
    obtain ⟨tx,xi⟩ := mem_filter.mp hx
    obtain ⟨ty,yi⟩ := mem_filter.mp hy
    exact inj tx ty (Prod.ext (xi.trans yi.symm) q)
  have cmp (i : M) (iL : i∈L) : (row S i).card ≤ (row T i).card+e := by
    have h := cap i iL
    change (row S i).card≤(((row S i).image label).erase none).card+e at h
    rwa [←hi i,card_image_of_injOn (rowinj i)] at h
  have cs : L.card*e=∑ _i∈L,e := by simp
  rw [card_eq_sum_card_fiberwise valid,card_eq_sum_card_fiberwise (fun x hx => valid x (ts hx)),cs]
  rw [←sum_add_distrib]
  exact sum_le_sum cmp

end Prune


section Combine

variable {J : Type*} [DecidableEq J]

/-- The actual off-diagonal count after two quotient-loss passes.
The starting set includes zero outputs as well as single-axis outputs. -/
theorem sparse_offdiag {N k e : ℕ} {r : ℝ}
    (hr : 0≤r) (hl : r<Real.sqrt 2)
    (hk : r+3<(Real.sqrt 2-r)*((k:ℝ)/3)) (hN : 2^k≤N)
    (S : Finset (ℕ×ℕ)) (ss : S⊆square N) (label : ℕ×ℕ → Option J)
    (row : ∀ T⊆S, ∀ i∈pts N, (T.filter (fun x => x.1=i)).card ≤
       (((T.filter (fun x => x.1=i)).image label).erase none).card+e)
    (col : ∀ T⊆S, ∀ i∈pts N, (T.filter (fun x => x.2=i)).card ≤
       (((T.filter (fun x => x.2=i)).image label).erase none).card+e)
    (dim : ∀ T⊆S, (∀ x∈T,label x≠none) →
      ∀ n, N/2^k<n → n≤N → ((marked T label n).card:ℝ)≤r*n) :
    N^2<(2^k)^2*((square N\S).card+2*N*e) := by
  have inRow : ∀ x∈S,x.1∈pts N := fun x hx => (square_mem.mp (ss hx)).1
  have inCol : ∀ x∈S,x.2∈pts N := fun x hx => (square_mem.mp (ss hx)).2.1
  obtain ⟨T,ts,_,rp,rt⟩ := prune_lines S Prod.fst label (pts N) e inRow (row S Subset.rfl)
  obtain ⟨U,ut,un,cp,ct⟩ := prune_lines T Prod.snd label (pts N) e
    (fun x hx => inCol x (ts hx)) (col T ts)
  have us := ut.trans ts
  have cap := dim U us un
  have prop : properOn U label := by
    intro x xu y yu eq
    exact ⟨fun a => rp (ut xu) (ut yu) (Prod.ext a eq),fun a => cp xu yu (Prod.ext a eq)⟩
  have h := density hr hl hk hN prop cap
  have psize : (pts N).card=N := by simp [pts]
  have bound : (square N \ U).card≤(square N \ S).card+2*N*e := by
    rw [psize] at rt ct
    rw [card_sdiff_of_subset ss,card_sdiff_of_subset (us.trans ss)]
    have eq : 2*N*e=N*e+N*e := by ring
    omega
  exact h.trans_le (Nat.mul_le_mul_left _ bound)

end Combine


section Label

variable {F J W : Type*} [Field F] [AddCommGroup W] [Module F W]

def Axis (b : Basis J F W) (x : W) (j : J) : Prop :=
  ∃ a : F, a≠0 ∧ x=a • b j

def mono (b : Basis J F W) (x : W) : Prop := x=0 ∨ ∃ j,Axis b x j

def axisLabel (b : Basis J F W) (x : W) : Option J := by
  classical
  exact if h : ∃ j,Axis b x j then some (Classical.choose h) else none

theorem axisLabel_some (b : Basis J F W) {x : W} {j : J} (h : axisLabel b x=some j) :
    Axis b x j := by
  classical
  unfold axisLabel at h
  split at h
  · rename_i e
    injection h with ee
    rw [←ee]
    exact Classical.choose_spec e
  · simp at h

theorem axisLabel_none (b : Basis J F W) {x : W} (hx : mono b x)
    (h : axisLabel b x=none) : x=0 := by
  rcases hx with e|e
  · exact e
  · classical
    simp [axisLabel,e] at h

theorem not_mono_iff (b : Basis J F W) (x : W) :
    (¬mono b x) ↔ 2≤(b.repr x).support.card := by
  classical
  constructor
  · intro nh
    by_contra! h
    have c : (b.repr x).support.card=0 ∨ (b.repr x).support.card=1 := by omega
    rcases c with z|o
    · apply nh
      left
      apply b.repr.injective
      have e : (b.repr x).support=∅ := card_eq_zero.mp z
      simpa using Finsupp.support_eq_empty.mp e
    · obtain ⟨j,hj⟩ := card_eq_one.mp o
      have ne : (b.repr x) j≠0 := Finsupp.mem_support_iff.mp (hj.symm ▸ mem_singleton_self j)
      apply nh
      right
      refine ⟨j,(b.repr x) j,ne,b.repr.injective ?_⟩
      rw [map_smul,Basis.repr_self,Finsupp.smul_single,smul_eq_mul,mul_one]
      ext i
      by_cases e : i=j
      · subst i
        simp
      · have n : i∉(b.repr x).support := by simp [hj,e]
        have hz : (b.repr x) i=0 := by
          by_contra h
          exact n (Finsupp.mem_support_iff.mpr h)
        rw [hz,Finsupp.single_eq_of_ne e]
  · intro h hm
    rcases hm with sz|⟨j,a,na,ax⟩
    · simp [sz] at h
    · rw [ax,map_smul,Basis.repr_self,Finsupp.smul_single,smul_eq_mul,mul_one,
        Finsupp.support_single_ne_zero j na,card_singleton] at h
      omega

end Label

section RowCap

variable {F E J V T : Type*} [Field F] [DecidableEq J]
  [AddCommGroup V] [Module F V] [FiniteDimensional F V]
  [AddCommGroup T] [Module F T]

/-- Projected single-axis rows, with zeros included, are precisely
the sublists to which the dimension-deficit estimate applies. -/
theorem axis_deficit (S : Finset E) (x : E→V) (q : V→ₗ[F] T) (b : Basis J F T)
    (hx : LinearIndependent F (fun i : S => x i.val))
    (hm : ∀ i∈S, mono b (q (x i))) :
    S.card ≤
      ((S.image fun i => axisLabel b (q (x i))).erase none).card+finrank F q.ker := by
  classical
  let a := fun l : Option J => l.elim 0 b
  let P := (S.image fun i => axisLabel b (q (x i))).erase none
  let A := P.image a
  have inc (i : S) : q (x i.val) ∈ Submodule.span F (↑A:Set T) := by
    cases eq : axisLabel b (q (x i.val)) with
    | none =>
      rw [axisLabel_none b (hm i.val i.property) eq]
      exact Submodule.zero_mem _
    | some j =>
      obtain ⟨c,_,e⟩ := axisLabel_some b eq
      rw [e]
      apply Submodule.smul_mem
      apply Submodule.subset_span
      exact mem_image.mpr ⟨some j,mem_erase.mpr ⟨by simp,mem_image.mpr ⟨i.val,i.property,eq⟩⟩,rfl⟩
  have pr := projected_deficit (fun i : S => x i.val) hx q A inc
  rw [Fintype.card_coe] at pr
  change S.card≤P.card+finrank F q.ker
  have ca : A.card≤P.card := card_image_le
  exact pr.trans (Nat.add_le_add_right ca _)

end RowCap


section Count

variable {F J T : Type*} [Field F] [AddCommGroup T] [Module F T] [FiniteDimensional F T]

theorem basis_axis_count (P : Finset (Option J)) (b : Basis J F T) (U : Submodule F T)
    (nz : ∀ j∈P,j≠none) (inU : ∀ j,some j∈P → b j∈U) : P.card≤finrank F U := by
  classical
  have nx (j : P) : ∃ c : J,j.val=some c := by
    cases e : j.val with
    | none => exact (nz j.val j.property e).elim
    | some d => exact ⟨d,rfl⟩
  let k (j : P) := Classical.choose (nx j)
  have ek (j : P) : j.val=some (k j) := Classical.choose_spec (nx j)
  have inj : Injective k := by
    intro x y h
    exact Subtype.ext ((ek x).trans ((congrArg some h).trans (ek y).symm))
  let v (j : P) : U := ⟨b (k j),inU (k j) (ek j ▸ j.property)⟩
  have lin : LinearIndependent F v := by
    apply LinearIndependent.of_comp U.subtype
    exact b.linearIndependent.comp k inj
  simpa only [Fintype.card_coe] using lin.fintype_card_le_finrank

end Count

section Assembly

variable {F V W T J : Type*} [Field F] [DecidableEq J]
  [AddCommGroup V] [Module F V] [AddCommGroup W] [Module F W] [FiniteDimensional F W]
  [AddCommGroup T] [Module F T] [FiniteDimensional F T]

def prefixSpan (B : V→ₗ[F] V→ₗ[F] W) (left right : ℕ→V) (n : ℕ) : Submodule F W :=
  Submodule.span F (Set.range fun e : pts n × pts n => B (left e.1.val) (right e.2.val))

/-- Quantitative finite flag obstruction, with arbitrary independent
adapted input sublists and an arbitrary quotient output basis. -/
theorem finite_flag {N k : ℕ} {r : ℝ}
    (hr : 0≤r) (hl : r<Real.sqrt 2)
    (hk : r+3<(Real.sqrt 2-r)*((k:ℝ)/3)) (hN : 2^k≤N)
    (B : V→ₗ[F] V→ₗ[F] W) (ns : ∀ x y,B x y=0 → x=0 ∨ y=0)
    (left right : ℕ→V)
    (ll : LinearIndependent F (fun i : pts N => left i.val))
    (lr : LinearIndependent F (fun i : pts N => right i.val))
    (q : W→ₗ[F] T) (b : Basis J F T)
    (dim : ∀ n, N/2^k<n → n≤N → (finrank F (prefixSpan B left right n):ℝ)≤r*n) :
    let x := fun z : ℕ×ℕ => q (B (left z.1) (right z.2))
    N^2 < (2^k)^2*(((square N).filter (fun z => 2≤(b.repr (x z)).support.card)).card
      + 2*N*finrank F q.ker) := by
  classical
  dsimp only
  let x := fun z : ℕ×ℕ => B (left z.1) (right z.2)
  let S := (square N).filter fun z => mono b (q (x z))
  let label := fun z => axisLabel b (q (x z))
  have ss : S⊆square N := filter_subset _ _
  have sm : ∀ z∈S,mono b (q (x z)) := fun _ h => (mem_filter.mp h).2
  have row (U : Finset (ℕ×ℕ)) (us : U⊆S) (i : ℕ) (hi : i∈pts N) :
      (U.filter (fun z => z.1=i)).card ≤
       (((U.filter (fun z => z.1=i)).image label).erase none).card+finrank F q.ker := by
    let A := U.filter (fun z => z.1=i)
    let em (z : A) : pts N := ⟨z.val.2,(square_mem.mp (ss (us (filter_subset _ _ z.property)))).2.1⟩
    have inj : Injective em := by
      intro a b eq
      have ea := (mem_filter.mp a.property).2
      have eb := (mem_filter.mp b.property).2
      exact Subtype.ext (Prod.ext (ea.trans eb.symm) (congrArg Subtype.val eq))
    have bi : left i≠0 := ll.ne_zero ⟨i,hi⟩
    have indep : LinearIndependent F (fun z : A => B (left i) (right (em z).val)) :=
      row_independent B ns (left i) bi (fun z : A => right (em z).val) (lr.comp em inj)
    have he (z : A) : B (left i) (right (em z).val)=x z.val := by
      have e := (mem_filter.mp z.property).2
      change B (left i) (right z.val.2)=B (left z.val.1) (right z.val.2)
      rw [e]
    simp_rw [he] at indep
    exact axis_deficit A x q b indep (fun z hz => sm z (us (filter_subset _ _ hz)))
  have col (U : Finset (ℕ×ℕ)) (us : U⊆S) (i : ℕ) (hi : i∈pts N) :
      (U.filter (fun z => z.2=i)).card ≤
       (((U.filter (fun z => z.2=i)).image label).erase none).card+finrank F q.ker := by
    let A := U.filter (fun z => z.2=i)
    let em (z : A) : pts N := ⟨z.val.1,(square_mem.mp (ss (us (filter_subset _ _ z.property)))).1⟩
    have inj : Injective em := by
      intro a b eq
      have ea := (mem_filter.mp a.property).2
      have eb := (mem_filter.mp b.property).2
      exact Subtype.ext (Prod.ext (congrArg Subtype.val eq) (ea.trans eb.symm))
    have bi : right i≠0 := lr.ne_zero ⟨i,hi⟩
    have indep : LinearIndependent F (fun z : A => B.flip (right i) (left (em z).val)) :=
      row_independent B.flip (fun a b h => Or.symm (ns b a h))
        (right i) bi (fun z : A => left (em z).val) (ll.comp em inj)
    have he (z : A) : B.flip (right i) (left (em z).val)=x z.val := by
      have e := (mem_filter.mp z.property).2
      change B (left z.val.1) (right i)=B (left z.val.1) (right z.val.2)
      rw [e]
    simp_rw [he] at indep
    exact axis_deficit A x q b indep (fun z hz => sm z (us (filter_subset _ _ hz)))
  have lim (U : Finset (ℕ×ℕ)) (_us : U⊆S) (un : ∀ z∈U,label z≠none)
      (n : ℕ) (hlo : N/2^k<n) (hhi : n≤N) :
      ((marked U label n).card:ℝ)≤r*n := by
    let Z := prefixSpan B left right n
    let P := marked U label n
    have pn (o : Option J) (p : o∈P) : o≠none := by
      obtain ⟨z,zz,rfl⟩ := mem_image.mp p
      exact un z (mem_inter.mp zz).2
    have pc (j : J) (p : some j∈P) : b j∈Z.map q := by
      obtain ⟨z,zz,e⟩ := mem_image.mp p
      obtain ⟨zi,zj,_⟩ := square_mem.mp (mem_inter.mp zz).1
      have inp : x z∈Z := Submodule.subset_span ⟨(⟨_,zi⟩,⟨_,zj⟩),rfl⟩
      obtain ⟨c,cn,ee⟩ := axisLabel_some b e
      have gg : q (x z) ∈ Z.map q := Submodule.mem_map_of_mem inp
      rw [ee] at gg
      simpa [smul_smul,cn] using (Z.map q).smul_mem c⁻¹ gg
    have h0 := basis_axis_count P b (Z.map q) pn pc
    have le : finrank F (Z.map q)≤finrank F Z := Submodule.finrank_map_le _ _
    exact (Nat.cast_le.mpr (h0.trans le)).trans (dim n hlo hhi)
  have h := sparse_offdiag hr hl hk hN S ss label row col lim
  have eq : (square N \ S)= (square N).filter (fun z => 2≤(b.repr (q (x z))).support.card) := by
    ext z
    simp only [mem_sdiff,mem_filter,S,←not_mono_iff]
    tauto
  rwa [eq] at h

end Assembly


section Fraction

open Filter

private theorem count_fraction {N k e M : ℕ}
    (h : N^2<(2^k)^2*(M+2*N*e))
    (he : (e:ℝ)≤(1/(2*((2:ℝ)^k)^2))*N/2) :
    (1/(2*((2:ℝ)^k)^2))*(N:ℝ)^2<(M:ℝ) := by
  let A := ((2:ℝ)^k)^2
  have ap : 0<A := by positivity
  let δ := 1/(2*A)
  change δ*(N:ℝ)^2<(M:ℝ)
  change (e:ℝ)≤δ*N/2 at he
  have hh : (N:ℝ)^2<A*((M:ℝ)+2*N*e) := by
    dsimp [A]
    exact_mod_cast h
  have low : (N:ℝ)^2/A<(M:ℝ)+2*N*e :=
    (div_lt_iff₀ ap).mpr (by simpa [mul_comm] using hh)
  have sc : (N:ℝ)^2/A=2*(δ*(N:ℝ)^2) := by
    dsimp [δ]
    field_simp
  rw [sc] at low
  have en := mul_le_mul_of_nonneg_left he (by positivity : 0≤2*(N:ℝ))
  nlinarith only [low,en]

/-- The density and cutoff depend only on the dimension profile. In particular
the target, quotient and its basis may all vary with the prefix size. -/
theorem uniform_fraction (d : ℕ→ℕ)
    (bdd : IsBoundedUnder (·≤·) atTop (fun n => (d n:ℝ)/n))
    (gap : limsup (fun n => (d n:ℝ)/n) atTop<Real.sqrt 2) :
    ∃ δ : ℝ, 0<δ ∧ ∃ N₀ : ℕ, ∀ N≥N₀,
      ∀ (F V W T J : Type*) [Field F] [DecidableEq J]
        [AddCommGroup V] [Module F V] [AddCommGroup W] [Module F W] [FiniteDimensional F W]
        [AddCommGroup T] [Module F T] [FiniteDimensional F T],
      ∀ (B : V→ₗ[F] V→ₗ[F] W), (∀ x y,B x y=0 → x=0 ∨ y=0) →
      ∀ (left right : ℕ→V),
        LinearIndependent F (fun i : pts N => left i.val) →
        LinearIndependent F (fun i : pts N => right i.val) →
        (∀ n≤N,finrank F (prefixSpan B left right n)≤d n) →
      ∀ (q : W→ₗ[F] T) (b : Basis J F T), (finrank F q.ker:ℝ)≤δ*N/2 →
        δ*(N:ℝ)^2≤(((square N).filter (fun z =>
          2≤(b.repr (q (B (left z.1) (right z.2)))).support.card)).card:ℝ) := by
  have sp : 0<Real.sqrt (2:ℝ) := by positivity
  obtain ⟨r,rr,rl⟩ := exists_between (max_lt gap sp)
  have hr : 0≤r := (le_max_right _ _).trans rr.le
  have eps : 0<Real.sqrt 2-r := sub_pos.mpr rl
  have ev := eventually_lt_of_limsup_lt ((le_max_left _ _).trans_lt rr) bdd
  obtain ⟨m,hm⟩ := eventually_atTop.mp ev
  obtain ⟨k,hk⟩ := exists_nat_gt (3*(r+3)/(Real.sqrt 2-r))
  have hk' : r+3<(Real.sqrt 2-r)*((k:ℝ)/3) := by
    have q := (div_lt_iff₀ eps).mp hk
    linarith
  let δ := 1/(2*((2:ℝ)^k)^2)
  refine ⟨δ, by positivity, 2^k*(m+1), ?_⟩
  intro N hN F V W T J _ _ _ _ _ _ _ _ _ _ B ns l v li vi cap q b hq
  have N2 : 2^k≤N :=
    (Nat.le_mul_of_pos_right _ (by omega : 0<m+1)).trans hN
  have hz : m+1≤N/2^k := by
    apply (Nat.le_div_iff_mul_le (by positivity : 0<2^k)).mpr
    rwa [Nat.mul_comm]
  have dim (n : ℕ) (lo : N/2^k<n) (hi : n≤N) :
      (finrank F (prefixSpan B l v n):ℝ)≤r*n := by
    have ep : (0:ℝ)<n := by exact_mod_cast (show 0<n by omega)
    have u := (div_lt_iff₀ ep).mp (hm n (by omega))
    exact (Nat.cast_le.mpr (cap n hi)).trans u.le
  exact (count_fraction (finite_flag hr rl hk' N2 B ns l v li vi q b dim) hq).le

variable {F V W T J : Type*} [Field F] [DecidableEq J]
  [AddCommGroup V] [Module F V] [AddCommGroup W] [Module F W] [FiniteDimensional F W]
  [AddCommGroup T] [Module F T] [FiniteDimensional F T]

/-- The positive fraction is uniform in both input bases and in
each quotient with at most δN/2 lost dimensions. The eventual
prefix-ratio hypothesis is the manuscript's strict limsup hypothesis. -/
theorem eventual_fraction (d : ℕ→ℕ)
    (bdd : IsBoundedUnder (·≤·) atTop (fun n => (d n:ℝ)/n))
    (gap : limsup (fun n => (d n:ℝ)/n) atTop<Real.sqrt 2) :
    ∃ δ : ℝ, 0<δ ∧ ∃ N₀ : ℕ, ∀ N≥N₀,
      ∀ (B : V→ₗ[F] V→ₗ[F] W), (∀ x y,B x y=0 → x=0 ∨ y=0) →
      ∀ (left right : ℕ→V),
        LinearIndependent F (fun i : pts N => left i.val) →
        LinearIndependent F (fun i : pts N => right i.val) →
        (∀ n≤N,finrank F (prefixSpan B left right n)≤d n) →
      ∀ (q : W→ₗ[F] T) (b : Basis J F T), (finrank F q.ker:ℝ)≤δ*N/2 →
        δ*(N:ℝ)^2≤(((square N).filter (fun z =>
          2≤(b.repr (q (B (left z.1) (right z.2)))).support.card)).card:ℝ) := by
  obtain ⟨δ, hδ, N₀, h⟩ := uniform_fraction d bdd gap
  exact ⟨δ, hδ, N₀, fun N hN => h N hN F V W T J⟩

end Fraction

end PrefixColours.Bilinear
