import WireMoments.Pivot
import WireMoments.Bridge
import Mathlib.Data.Fintype.EquivFin

/-! Residuals, one signal and independent base values form exact coordinates. -/
namespace WireMoments
abbrev Spin (I K : Type*) := (I → K) × (I → K) × (I → K)
abbrev Free (n : ℕ) (K : Type*) :=
  K × K × K × (Fin (n+1) → K) × (Fin (n+1) → K) × (Fin (n+1) → K)

namespace Stencil
variable {I K : Type*} [Fintype I] {n : ℕ} (p : Stencil I n)

abbrev Less (K : Type*) := {i : I // i≠p.a} → K
abbrev Box (K : Type*) := p.Less K × p.Less K × K × Free n K

variable [CommRing K]
def record (z : Spin I K) : p.Box K :=
  let x := z.1
  let y := z.2.1
  let v := z.2.2
  (fun i => arm p.R p.W x v i.val, fun i => arm p.twist p.S y v i.val,
   cur p.R v (p.A 0), v p.a, v p.b, v p.c, fun j => v (p.A j.val),
   fun j => x (p.westBase j), fun j => y (p.southBase j))

theorem reconstruct : Function.Injective (@record I K _ n p _) := by
  rintro ⟨x,y,v⟩ ⟨u,w,z⟩ eq
  simp only [record,Prod.mk.injEq] at eq
  obtain ⟨l,r,g,a,b,c,h,e,f⟩ := eq
  have hx := pivot_eq p.a (x:=x) (v:=v) (y:=u) (u:=z) (R:=p.R) (P:=p.W)
    (fun i hi => congrFun l ⟨i,hi⟩)
  have hy := pivot_eq p.a (x:=y) (v:=v) (y:=w) (u:=z) (R:=p.twist) (P:=p.S)
    (fun i hi => congrFun r ⟨i,hi⟩)
  have gg : cur p.R (v-z) (p.A 0) = 0 := by
    calc
      _ = cur p.R v (p.A 0) - cur p.R z (p.A 0) := by simp only [cur,Pi.sub_apply]; abel
      _ = 0 := sub_eq_zero.mpr g
  have q := p.middle hx hy gg (sub_eq_zero.mpr a) (sub_eq_zero.mpr b) (sub_eq_zero.mpr c)
    (fun j => sub_eq_zero.mpr (congrFun h j))
  rw [q] at hx hy
  have qx := anchor p.hitW hx (fun j => sub_eq_zero.mpr (congrFun e j))
  have qy := anchor p.hitS hy (fun j => sub_eq_zero.mpr (congrFun f j))
  rw [sub_eq_zero.mp qx,sub_eq_zero.mp qy,sub_eq_zero.mp q]

variable [DecidableEq I] [Fintype K]
omit [CommRing K] in
theorem card_free : Fintype.card (Free n K) = Fintype.card K ^ (3*n+6) := by
  simp only [Free,Fintype.card_prod,Fintype.card_fun,Fintype.card_fin]
  conv_rhs => rw [show 3*n+6=1+(1+(1+((n+1)+((n+1)+(n+1))))) by omega]
  simp only [pow_add,pow_one]

theorem chart : Function.Bijective (@record I K _ n p _) := by
  rw [Fintype.bijective_iff_injective_and_card]
  refine ⟨p.reconstruct,?_⟩
  have e : Fintype.card {i : I // i≠p.a} = 3*n+4 := by
    rw [Fintype.card_subtype_compl (fun i => i=p.a),Fintype.card_subtype_eq,p.size]
    omega
  simp only [Spin,Box,Less,Fintype.card_prod,Fintype.card_fun,e,p.size,Free,Fintype.card_fin]
  ring

end Stencil
end WireMoments
