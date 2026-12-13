import DigitTPP.Encode

/-! Transport the six factors of a right-quotient collision to three frames. -/
noncomputable section
namespace DigitTPP
open SemidirectProduct
variable {B r : ℕ} [NeZero r]

def element (h : 1 < B) (x : Cyc r → ℤ) (i : Cyc r) : Wheel r h :=
  ⟨Multiplicative.ofAdd (enc h x),i⟩

lemma step {r m : ℕ} {f : Cyc r →* ZMod m} (g x y : Cyc m ⋊[action f] Cyc r) :
    (g*(x*y⁻¹)).left.toAdd =
      g.left.toAdd + f g.right * x.left.toAdd -
        f ((g*(x*y⁻¹)).right) * y.left.toAdd := by
  change g.left.toAdd + f g.right *
    (x.left.toAdd + f x.right * (f y.right⁻¹ * -y.left.toAdd)) =
    g.left.toAdd + _ - f (g.right * (x.right*y.right⁻¹)) * _
  rw [map_mul,map_mul]
  ring

lemma whole {r m : ℕ} {f : Cyc r →* ZMod m} (x x' y y' z z' : Cyc m ⋊[action f] Cyc r)
    (e : (x*x'⁻¹)*(y*y'⁻¹)*(z*z'⁻¹)=1) :
    let a := (x*x'⁻¹).right
    let b := (x*x'⁻¹*(y*y'⁻¹)).right
    b*(z.right*z'.right⁻¹) = 1 ∧
    x.left.toAdd - f a * x'.left.toAdd + f a * y.left.toAdd -
      f b * y'.left.toAdd + f b * z.left.toAdd - z'.left.toAdd = 0 := by
  refine ⟨congrArg SemidirectProduct.right e,?_⟩
  have k := step (x*x'⁻¹*(y*y'⁻¹)) z z'
  rw [e,step] at k
  have p := step (1 : Cyc m ⋊[action f] Cyc r) x x'
  rw [one_mul,one_right,map_one,one_mul,one_left] at p
  rw [p,one_right,map_one (f),one_left] at k
  simpa using k.symm

lemma coordinates (h : 1 < B) (x x' y y' z z' : Cyc r → ℤ)
    (i i' j j' k k' : Cyc r)
    (e : (element h x i * (element h x' i')⁻¹) *
      (element h y j * (element h y' j')⁻¹) *
      (element h z k * (element h z' k')⁻¹) = 1) :
    let a := i*i'⁻¹
    let b := a*(j*j'⁻¹)
    b*(k*k'⁻¹)=1 ∧
      enc h (fun t => x t - x' (a⁻¹*t) + y (a⁻¹*t) - y' (b⁻¹*t) + z (b⁻¹*t) - z' t) = 0 := by
  let a := i*i'⁻¹
  let b := a*(j*j'⁻¹)
  obtain ⟨u,v⟩ := whole _ _ _ _ _ _ e
  refine ⟨u,?_⟩
  change enc h (x - (fun t => x' (a⁻¹*t)) + (fun t => y (a⁻¹*t)) -
      (fun t => y' (b⁻¹*t)) + (fun t => z (b⁻¹*t)) - z') = 0
  simp only [map_sub,map_add,equivariant]
  exact v

end DigitTPP
