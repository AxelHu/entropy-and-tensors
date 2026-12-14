import BiasCompression.Trilinear

/-! Expanding an entire quotient costs at most its length.
The ambient domain need not split over that quotient. -/
namespace LayerPacking
open BiasCompression
noncomputable section
variable {X Y M : Type*} [AddCommGroup X] [AddCommGroup Y] [AddCommGroup M]
  {d : ℕ}

def bill (l : List (Row d X M)) := (l.map fun r => Real.log r.q).sum

lemma term (a : Axis Y) (f : Y →ₗ[ℤ] M) (g : X →ₗ[ℤ] Y)
    (hd : ∀ y, d • f y = 0) (h : f a.gen ≠ 0) :
    ∃ r : Row d X M, Real.log r.q ≤ Real.log a.n ∧ ∀ x, r.eval x = f (a.proj (g x)) := by
  let v := f a.gen
  let q := addOrderOf v
  have hv : q • v = 0 := addOrderOf_dvd_iff_nsmul_eq_zero.mp dvd_rfl
  have hq : q ∣ a.n :=
    addOrderOf_dvd_iff_nsmul_eq_zero.mpr (by unfold v; rw [← map_nsmul,a.kill,map_zero])
  have hp : IsPrimePow q := a.prime.dvd hq (by
    intro he;rw [he,one_smul] at hv;exact h hv)
  haveI : NeZero q := ⟨by have := hp.one_lt; omega⟩
  haveI : NeZero a.n := ⟨by have := a.prime.one_lt; omega⟩
  let r := (ZMod.castHom hq (ZMod q)).toAddMonoidHom.toIntLinearMap.comp (a.coord.comp g)
  refine ⟨⟨q,hp,addOrderOf_dvd_iff_nsmul_eq_zero.mpr (hd _),r,v,rfl⟩,?_, fun x => ?_⟩
  · exact Real.log_le_log (by exact_mod_cast NeZero.pos q)
      (by exact_mod_cast Nat.le_of_dvd (NeZero.pos a.n) hq)
  rw [Axis.form,map_nsmul]
  change (r x).val • v = (a.coord (g x)).val • v
  rw [← sectionOf_nat v hv, ← sectionOf_nat v hv, ZMod.natCast_zmod_val,ZMod.natCast_val]
  rfl

lemma whole_aux (m : ℕ) : ∀ {Y : Type*} [AddCommGroup Y] [Finite Y]
    (f : Y →ₗ[ℤ] M) (g : X →ₗ[ℤ] Y), Nat.card Y ≤ m → (∀ y, d • f y = 0) →
    ∃ l : List (Row d X M), bill l ≤ vol Y ∧ ∀ x, f (g x) = expand l x := by
  induction m using Nat.strong_induction_on with
  | h m ih =>
    intro Y _ _ f g hy hd
    cases subsingleton_or_nontrivial Y with
    | inl hs =>
      exact ⟨[],by simpa [bill] using vol_nonneg Y,fun x => by
        rw [hs.elim (g x) 0,map_zero];rfl⟩
    | inr =>
      obtain ⟨n, hn, π, sur, step⟩ := pivot (X:=Y)
      haveI : NeZero n := ⟨by have := hn.one_lt; omega⟩
      let K := π.ker
      have hs := BiasCompression.split π
      rw [LinearMap.range_eq_top.mpr sur,vol_top,show vol (ZMod n) = Real.log n from by
        rw [vol,Nat.card_zmod]] at hs
      change vol Y = vol K + Real.log n at hs
      have hp : 0 < Real.log n := Real.log_pos (by exact_mod_cast hn.one_lt)
      have hk : Nat.card K < Nat.card Y := by
        by_contra! h
        have hv : vol Y ≤ vol K := Real.log_le_log (pos _) (by exact_mod_cast h)
        linarith
      obtain ⟨y,hy'⟩ := sur 1
      obtain ⟨t,he,hne⟩ := step y hy'
      let a : Axis Y := ⟨n,hn,π,t • y,hne⟩
      let p : Y →ₗ[ℤ] K := (LinearMap.id - a.proj).codRestrict K (by
        intro x
        change π (x - sectionOf (t • y) hne (π x)) = 0
        rw [map_sub,sec π _ hne he,sub_self])
      obtain ⟨l,c,e⟩ := ih (Nat.card K) (hk.trans_le hy) (f.comp K.subtype) (p.comp g)
        le_rfl (fun _ => hd _)
      have eq (x : X) : f (g x) = f (a.proj (g x)) + expand l x := by
        rw [← e x]
        change f (g x) = f (a.proj (g x)) + f (g x - a.proj (g x))
        rw [map_sub,add_sub_cancel]
      by_cases h : f a.gen = 0
      · refine ⟨l, by linarith, fun x => ?_⟩
        rw [eq,Axis.form,map_nsmul,h,smul_zero,zero_add]
      obtain ⟨r,cr,er⟩ := term a f g hd h
      refine ⟨r::l,?_,fun x => ?_⟩
      · change Real.log r.q + bill l ≤ _
        change Real.log r.q ≤ Real.log n at cr
        linarith
      change f (g x) = r.eval x + expand l x
      rw [eq,er]

theorem whole [Finite Y] (f : Y →ₗ[ℤ] M) (g : X →ₗ[ℤ] Y)
    (hd : ∀ y, d • f y = 0) :
    ∃ l : List (Row d X M), bill l ≤ vol Y ∧ ∀ x, f (g x) = expand l x :=
  whole_aux _ f g le_rfl hd

#print axioms whole

end
end LayerPacking
