import BinaryHyperplanes.Hyperplane
import Mathlib.Data.Fintype.EquivFin

/-! The four prescribed input bits count all ordered representations
of a fixed nonzero output in a symmetric binary division tensor. -/

noncomputable section
open Module Function Finset

namespace BinaryHyperplanes.FourCells

variable {V W : Type*} [AddCommGroup V] [Module K V] [FiniteDimensional K V]
  [AddCommGroup W] [Module K W] [FiniteDimensional K W]

def count (B : V→ₗ[K] V→ₗ[K] W) (e : W) (ell : Dual K V) (i j : K) : ℕ :=
  Nat.card {p : V×V // B p.1 p.2=e ∧ ell p.1=i ∧ ell p.2=j}

/-- The four cell counts in §1, with the nonzero-output condition. -/
theorem four_cell_counts (B : V→ₗ[K] V→ₗ[K] W)
    (dim : finrank K V=finrank K W)
    (sym : ∀ x y,B x y=B y x) (nz : ∀ x y,B x y=0 → x=0 ∨ y=0)
    (ell : Dual K V) (hn : ell≠0) (e : W) (he : e≠0) :
    let t := 2^finrank K ell.ker
    let m := count B e ell 0 0
    count B e ell 0 1=t-1-m ∧ count B e ell 1 0=t-1-m ∧ count B e ell 1 1=m+1 := by
  classical
  haveI : Finite V := Module.finite_of_finite K
  letI := Fintype.ofFinite V
  letI := Fintype.ofFinite ell.ker
  let P := univ.filter (fun p : V×V => B p.1 p.2=e)
  let R := P.filter (fun p => ell p.1=0)
  let S (i j : K) := P.filter (fun p => ell p.1=i ∧ ell p.2=j)
  have one (x : V) (hx : x≠0) : ∃! y, B x y=e := by
    have inj : Injective (B x) := (injective_iff_map_eq_zero _).mpr
      fun y h => (nz x y h).resolve_left hx
    obtain ⟨y,hy⟩ := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank dim).mp inj e
    exact ⟨y,hy,fun y' hy' => inj (hy'.trans hy.symm)⟩
  have xnonzero (p : V×V) (hp : p∈P) : p.1≠0 := by
    intro z
    have h := (mem_filter.mp hp).2
    rw [z,map_zero,LinearMap.zero_apply] at h
    exact he h.symm
  have pc : #P = #(univ.filter fun x : V => x≠0) := by
    refine card_bij (fun p _ => p.1) (fun p hp => mem_filter.mpr ⟨mem_univ _,xnonzero p hp⟩) ?_ ?_
    · intro p hp q hq H
      change p.1=q.1 at H
      apply Prod.ext H
      have E := (mem_filter.mp hp).2
      have EE := (mem_filter.mp hq).2
      rw [←H] at EE
      obtain ⟨u,_,uniq⟩ := one p.1 (xnonzero p hp)
      exact (uniq p.2 E).trans (uniq q.2 EE).symm
    · intro x hx
      obtain ⟨y,hy,_⟩ := one x (mem_filter.mp hx).2
      exact ⟨(x,y),mem_filter.mpr ⟨mem_univ _,hy⟩,rfl⟩
  have rc : #R = #(univ.filter fun x : ell.ker => x≠0) := by
    refine card_bij (fun p hp => ⟨p.1,(mem_filter.mp hp).2⟩)
      (fun p hp => mem_filter.mpr ⟨mem_univ _,fun h =>
        xnonzero p (mem_filter.mp hp).1 (congrArg Subtype.val h)⟩) ?_ ?_
    · intro p hp q hq H
      have h := congrArg Subtype.val H
      apply Prod.ext h
      have E := (mem_filter.mp (mem_filter.mp hp).1).2
      have EE := (mem_filter.mp (mem_filter.mp hq).1).2
      change p.1=q.1 at h
      rw [←h] at EE
      obtain ⟨u,_,uniq⟩ := one p.1 (xnonzero p (mem_filter.mp hp).1)
      exact (uniq p.2 E).trans (uniq q.2 EE).symm
    · intro x hx
      have z : x.val≠0 := fun h => (mem_filter.mp hx).2 (Subtype.ext h)
      obtain ⟨y,hy,_⟩ := one x.val z
      exact ⟨(x.val,y),mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,hy⟩,x.property⟩,rfl⟩
  have pc' : #P=2^finrank K V-1 := by
    have e : (univ.filter fun x : V => x≠0) = (univ : Finset V).erase 0 := by ext; simp
    rw [pc,e,card_erase_of_mem (mem_univ 0),card_univ,
      Module.card_eq_pow_finrank (K:=K) (V:=V),ZMod.card]
  have rc' : #R=2^finrank K ell.ker-1 := by
    have e : (univ.filter fun x : ell.ker => x≠0) = (univ : Finset ell.ker).erase 0 := by ext; simp
    rw [rc,e,card_erase_of_mem (mem_univ 0),card_univ,
      Module.card_eq_pow_finrank (K:=K) (V:=ell.ker),ZMod.card]
  have cells (i j : K) : count B e ell i j = #(S i j) := by
    unfold count
    rw [Nat.card_eq_fintype_card,←Fintype.card_coe]
    apply Fintype.card_congr
    exact Equiv.subtypeEquivRight fun p => by simp [S,P]
  have mid : #(S 0 1)=#(S 1 0) := by
    refine card_bij' (fun p _ => p.swap) (fun p _ => p.swap) ?_ ?_ ?_ ?_
    · rintro ⟨x,y⟩ hx
      simpa only [S,P,mem_filter,mem_univ,true_and,Prod.swap_prod_mk,sym y x,and_comm] using hx
    · rintro ⟨x,y⟩ hx
      simpa only [S,P,mem_filter,mem_univ,true_and,Prod.swap_prod_mk,sym y x,and_comm] using hx
    · rintro ⟨x,y⟩ _; rfl
    · rintro ⟨x,y⟩ _; rfl
  have row : #(S 0 0)+#(S 0 1)=#R := by
    have u := card_filter_add_card_filter_not (s:=R) (fun p => ell p.2=0)
    have f0 : R.filter (fun p => ell p.2=0)=S 0 0 := by ext; simp [R,S,and_assoc]
    have f1 : R.filter (fun p => ell p.2≠0)=S 0 1 := by
      ext x
      simp only [R,S,mem_filter]
      constructor
      · rintro ⟨⟨a,b⟩,c⟩
        exact ⟨a,b,(bit _).resolve_left c⟩
      · rintro ⟨a,b,c⟩
        exact ⟨⟨a,b⟩,c.trans_ne one_ne_zero⟩
    rw [f0,f1] at u
    exact u
  have total : #(S 0 0)+#(S 0 1)+#(S 1 0)+#(S 1 1)=#P := by
    have u := card_filter_add_card_filter_not (s:=P) (fun p => ell p.1=0)
    let T := P.filter (fun p => ell p.1≠0)
    have v := card_filter_add_card_filter_not (s:=T) (fun p => ell p.2=0)
    have step (c : K) : (c≠0) = (c=1) :=
      propext ⟨fun h => (bit _).resolve_left h,fun h => h.trans_ne one_ne_zero⟩
    have f0 : T.filter (fun p => ell p.2=0)=S 1 0 := by
      ext x
      simp [T,S,step,and_assoc]
    have f1 : T.filter (fun p => ell p.2≠0)=S 1 1 := by
      ext x
      simp [T,S,step,and_assoc]
    rw [f0,f1] at v
    change #R+#T=#P at u
    omega
  rw [←dimker ell hn,pow_succ] at pc'
  dsimp only
  simp only [cells]
  have tpos : 0<2^finrank K ell.ker := by positivity
  omega


omit [FiniteDimensional K V] [FiniteDimensional K W] in
theorem zero_cell_eq_representations (B : V→ₗ[K] V→ₗ[K] W)
    (ell : Dual K V) (e : W) :
    count B e ell 0 0=Nat.card {p : ell.ker×ell.ker // B p.1.val p.2.val=e} := by
  unfold count
  apply Nat.card_congr
  exact
    { toFun := fun p => ⟨(⟨p.val.1,p.property.2.1⟩,⟨p.val.2,p.property.2.2⟩),p.property.1⟩
      invFun := fun p => ⟨(p.val.1.val,p.val.2.val),p.property,p.val.1.property,p.val.2.property⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }

/-- For dimension at least four, each of the four actual pairs of
input bits has a representative of every nonzero output. -/
theorem all_prescribed_bits (B : V→ₗ[K] V→ₗ[K] W)
    (dim : finrank K V=finrank K W) (big : 4≤finrank K V)
    (sym : ∀ x y,B x y=B y x) (nz : ∀ x y,B x y=0 → x=0 ∨ y=0)
    (ell : Dual K V) (hn : ell≠0) (e : W) (he : e≠0) (i j : K) :
    ∃ x y, B x y=e ∧ ell x=i ∧ ell y=j := by
  have d := dimker ell hn
  have h := hyperplane_bounds B dim big sym nz ell.ker d e he
  rw [←zero_cell_eq_representations B ell e] at h
  have poweq : 2^finrank K V=2*(2^finrank K ell.ker) := by
    rw [←d,pow_succ,mul_comm]
  obtain ⟨a,b,c⟩ := four_cell_counts B dim sym nz ell hn e he
  rw [poweq] at h
  have p : 0<count B e ell i j := by
    rcases bit i with hi|hi <;> rcases bit j with hj|hj <;> rw [hi,hj] <;> omega
  obtain ⟨⟨⟨x,y⟩,left,right₁,right₂⟩⟩ := (Nat.card_pos_iff.mp p).1
  exact ⟨x,y,left,right₁,right₂⟩

end BinaryHyperplanes.FourCells
