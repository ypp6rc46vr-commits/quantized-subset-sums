import Check119.Arity121
namespace Four121

def bit (a : ℤ) := a=0 ∨ a=1
def sign (a : ℤ) := a=1 ∨ a= -1
def tri (a : ℤ) := -1≤a ∧ a≤1
def rel (i j k : ℤ) := tri (i+j-2*k)
def four (x : ℤ) := x= -3 ∨ x= -1 ∨ x=1 ∨ x=3

theorem clause (a b c : ℤ) (ha : bit a) (hb : bit b) (hc : bit c) :
    (a=1 ∨ b=1 ∨ c=1) ↔ ∃ u, bit u ∧ rel a b (1-u) ∧ rel (1-u) c 1 := by
  unfold bit rel tri at *
  constructor
  · intro h
    by_cases z : a+b=0
    · exact ⟨1, by omega⟩
    exact ⟨0,by omega⟩
  · rintro ⟨u,h⟩
    omega

theorem complement (i j : ℤ) :
    rel i j 0 ∧ rel i j 1 ↔ i+j=1 := by unfold rel tri;omega

theorem values (p q s c d : ℤ) (a : sign p) (b : sign q) (f : sign s)
    (g : sign c) (h : sign d) : four (p+q-s) ∧ four (p-c+d) := by
  unfold sign four at *
  omega

-- y = 2(Y-X_l), E is also doubled.
theorem recover (y z e f : ℤ) (a : -9≤y ∧ y≤9) (b : -9≤z ∧ z≤9)
    (g : sign e) (h : sign f) (r : y+16*e=z+16*f) : y=z ∧ e=f := by
  unfold sign at *
  omega

theorem partialRead (c p e : ℤ) (a : sign c) (b : sign p) (f : sign e) :
    p-c+8*e∈({-10,-8,-6,6,8,10} : Finset ℤ) := by
  unfold sign at *
  simp only [Finset.mem_insert,Finset.mem_singleton]
  omega

theorem restrict (k : ℤ) (z : rel 0 1 k) : bit k := by unfold rel tri bit at *;omega
theorem same (k : ℤ) (z : rel 0 0 k) : k=0 := by unfold rel tri at *;omega

theorem necessity (i j k A B s : ℤ) (a : A=i) (b : B=j)
    (h : A+B-2*k=s) (u : tri s) : rel i j k := by unfold rel tri at *;omega

theorem signPair (x : ℤ) (h : tri x) : ∃ u v, sign u ∧ sign v ∧ u-v=2*x := by
  unfold tri sign at *
  by_cases a : x=0
  · exact ⟨1,1,by omega⟩
  exact ⟨x,-x,by omega⟩

theorem realize (i j k : ℤ) (a : bit i) (b : bit j) (c : bit k) (r : rel i j k) :
    let p := i-k
    let q := j-k
    let s := i+j-2*k
    tri p ∧ tri q ∧ tri s ∧ p+q-s=0 ∧ k+p=i ∧ k+q=j ∧ k-i+p=0 ∧ k-j+q=0 := by
  unfold bit rel tri at *
  dsimp
  omega

-- A difference of two cyclic trajectories starting at a common value.
theorem cycle (n : ℕ) (x h : ℕ → ℚ) (start : x 0=0) (stop : x n=0)
    (step : ∀ i,i<n → x (i+1)=2*x i+h i)
    (alph : ∀ i,i<n → h i= -2 ∨ h i=0 ∨ h i=2) :
    ∀ i,i<n → h i=0 := by
  have far : ∀ i,i≤n → x i≤ -2 ∨ x i=0 ∨ 2≤x i := by
    intro i
    induction i with
    | zero => exact fun _ => Or.inr (Or.inl start)
    | succ i ih =>
      intro w
      rw [step i w]
      rcases ih (by omega) with e|e|e <;> rcases alph i w with f|f|f <;>
        first | left; linarith | right;left;linarith | right;right;linarith
  have all : ∀ j,j≤n → x (n-j)=0 := by
    intro j
    induction j with
    | zero => simpa using fun _ : 0≤n => stop
    | succ j ih =>
      intro w
      let i := n-(j+1)
      have p : i<n := by unfold i;omega
      have t : x (i+1)=0 := by rw [show i+1=n-j by unfold i;omega];exact ih (by omega)
      rw [step i p] at t
      change x i=0
      rcases far i p.le with e|e|e <;> rcases alph i p with f|f|f <;> linarith
  have z : ∀ i,i≤n → x i=0 := fun i u => by simpa [Nat.sub_sub_self u] using all (n-i) (by omega)
  intro i u
  linarith [z i u.le,z (i+1) u,step i u]

theorem offset (x y h k w v : ℚ) (b : w=v ∨ w-v=h-k)
    (u : x≠y) (t : 2*x+h≠2*y+k) : 2*x+w≠2*y+v := by
  intro e
  rcases b with b|b
  · apply u;linarith
  · apply t;linarith

theorem cross (p q s h p' q' s' h' : ℤ)
    (a : sign p) (b : sign q) (c : sign s) (d : sign h)
    (e : sign p') (f : sign q') (g : sign s') (i : sign h')
    (u : p+2*q=p'+2*q') (v : p-h+2*s=p'-h'+2*s') :
    p=p' ∧ h=h' ∧ four (p+2*q) ∧ four (-h+2*s) := by
  unfold sign four at *
  omega

-- Fixed-link slice, in the *given* arbitrary order. None labels a constant.
open Finset
open scoped Classical
noncomputable section
local instance (priority := high) useChoice (p : Prop) : Decidable p := Classical.propDecidable p
theorem project {S T I : Type} [Nonempty S] (inc : S → T)
    (old : S → I → ℚ) (new : T → ℕ → ℚ) (label : ℕ → Option I)
    (shift : ℕ → ℚ)
    (slice : ∀ x j, new (inc x) j=(match label j with
      | none => 0
      | some i => old x i) + shift j)
    (X : Finset S) (Y : Finset T) (sub : ∀ x∈X,inc x∈Y)
    (base : S) (i : I) (k : ℕ) (atK : label k=some i)
    (prev : Set I) (prior : ∀ j,j<k → ∀ a,label j=some a → a∈prev) :
    ((X.filter (fun x => ∀ a∈prev,old x a=old base a)).image (fun x => old x i)).card ≤
    ((Y.filter (fun y => ∀ j,j<k → new y j=new (inc base) j)).image (fun y => new y k)).card := by
  apply Arity121.compare inc
  · intro x hx pre
    refine ⟨sub x hx,?_⟩
    intro j hj
    rw [slice,slice]
    cases e : label j with
    | none => rfl
    | some a => simp [pre a (prior j hj a e)]
  intro x _ y _ eq
  simpa [slice,atK] using eq
end
end Four121
