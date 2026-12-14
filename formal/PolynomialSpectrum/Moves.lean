import PolynomialSpectrum.Restrictions
import PolynomialSpectrum.SplitKernel
import PolynomialSpectrum.Support

/-! The subgroup of pattern shifts obtained by Fourier testing. -/
noncomputable section
namespace PolynomialSpectrum
open BiasSpectrum Set Filter Topology
open scoped BigOperators Classical Ordinal


variable {d : ℕ} {u : Ultrafilter ℕ}
  {X Y : ℕ → Type} [∀ n, AddCommGroup (X n)] [∀ n, AddCommGroup (Y n)]
  {A : Type} [AddCommGroup A] {P : ∀ n, X n × Y n → A}
  {U V : Type} [AddCommGroup U] [AddCommGroup V]

abbrev moves (d : ℕ) (u : Ultrafilter ℕ) (P : ∀ n, X n × Y n → A) (U V : Type)
    [AddCommGroup U] [AddCommGroup V] :=
  quiet d u (marks (fun n => X n × (U →+ X n)) (fun n => V →+ Y n))
    (fun n => tab (U:=U) (V:=V) (P n))

def Present (u : Ultrafilter ℕ) (P : ∀ n, X n × Y n → A) (R : U × V → A) :=
  ∀ᶠ n in u, Occurs (P n) R

lemma Present.move [Fintype U] [Fintype V] [Fintype A]
    [∀ n, Fintype (X n)] [∀ n, Fintype (Y n)] {R H : U × V → A}
    (h : Present u P R) (hp : ∀ n, Split (d+1) (P n)) (hH : H ∈ moves d u P U V) :
    Present u P (R+H) :=
  shift_support (P:=fun n => tab (U:=U) (V:=V) (P n))
    (V:=marks (fun n => X n × (U →+ X n)) (fun n => V →+ Y n))
    (fun n => (hp n).tabGood U V) (fun χ hc => quiet_kills hH χ hc) h

def turn (a : U) : (U × V → A) →+ (U × V → A) :=
  packHom (fun R z => R (z.1+a,z.2)) (fun _ _ => rfl)

def shiftRows {B C : Type} [AddCommGroup B] [AddCommGroup C] (V : Type)
    [AddCommGroup V] (a : U) : Row U V B C →+ Row U V B C :=
  packHom (fun s => ((s.1.1 + s.1.2 a,s.1.2),s.2)) (by
    rintro ⟨⟨x,h⟩,k⟩ ⟨⟨y,f⟩,g⟩
    refine Prod.ext ?_ rfl
    refine Prod.ext ?_ rfl
    change x+y + (h a+f a) = (x+h a)+(y+f a)
    abel)

lemma turn_mem {H : U × V → A} (hH : H ∈ moves d u P U V) (a : U) :
    turn a H ∈ moves d u P U V := by
  apply AddSubgroup.mem_iInf.mpr
  intro w
  apply quiet_kills hH (w.val.compAddMonoidHom (turn a))
  have hs := w.property.pull
    (W:=marks (fun n => X n × (U →+ X n)) (fun n => V →+ Y n))
    (fun n => shiftRows (B:=X n) (C:=Y n) V a)
    (fun _ _ => Prod.ext (Prod.ext (zero_add _) rfl) rfl)
  apply hs.congr
  intro n s
  change w.val (tab (P n) (shiftRows V a s)) = w.val (turn a (tab (P n) s))
  apply congrArg
  funext z
  change P n (s.1.1+s.1.2 a+s.1.2 z.1,s.2 z.2) = P n (s.1.1+s.1.2 (z.1+a),s.2 z.2)
  rw [map_add,add_assoc,add_comm (s.1.2 a)]

end PolynomialSpectrum
