import Std

/-! A fully finite, executable subsolution check. Index m denotes modulus 3^(m+1).
A floating-point hint may propose any integer. Only the exact power comparison matters. -/
namespace Syracuse

def scale : Nat := 2^35
def weight : Nat := 2^30
def width (m : Nat) : Nat := 3^(m+1)
def value (a : Array Nat) (i : Nat) := a[i]?.getD 0

def rhs (n : Nat) (a : Array Nat) (i : Nat) : Nat :=
  let w := 2*i % n
  if w%3 == 1 then 3 * value a (w/3) else 0

/-- Advance by dividing the residue by two modulo the odd modulus. -/
def walk (n : Nat) (prev : Array Nat) :
    Nat → Nat → Nat → Array Nat → Array Nat
  | 0, _, _, arr => arr
  | fuel+1, w, v, arr =>
    let i := (w + w%2*n)/2
    let y := (v + if w%3 == 1 then 3 * value prev (w/3) else 0)/2
    walk n prev fuel i y (arr.setIfInBounds i y)

def table : Nat → Array Nat
  | 0 => #[0, 2*scale/3, 4*scale/3]
  | m+1 =>
    let n := width (m+1)
    walk n (table m) (2*(n/3)+96) (2^96 % n) 0 (Array.replicate n 0)

def allBelow (p : Nat → Bool) : Nat → Bool
  | 0 => true
  | k+1 => if p k then allBelow p k else false

def sumBelow (f : Nat → Nat) : Nat → Nat → Nat
  | 0, acc => acc
  | k+1, acc => sumBelow f k (acc + f k)

def localCheck (n : Nat) (a b : Array Nat) (i : Nat) : Bool :=
  decide (2 * value b i ≤ value b (2*i%n) + rhs n a i)

def tests : Nat → Bool
  | 0 => true
  | m+1 => tests m && allBelow (localCheck (width (m+1)) (table m) (table (m+1))) (width (m+1))

def hint (x : Nat) : Nat :=
  let t := Float.pow (x.toUInt64.toFloat / 34359738368.0) 1.6
  (t*1073741824.0).toUInt64.toNat - 1

def ticket (x : Nat) : Nat :=
  if x == 0 then 0 else
  let y := hint x
  if y^5 * 2^130 ≤ x^8 then y else 0

def score (m : Nat) : Nat :=
  let a := table m
  sumBelow (fun i => ticket (value a i)) (width m) 0

def passes (m : Nat) : Bool :=
  tests m && decide (2241492 * (2*3^m) * weight ≤ 1000000 * score m)

end Syracuse

