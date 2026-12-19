import Mathlib.Tactic.Choose
import Mathlib.Data.Rat.Lemmas
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Image
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
namespace Arity121
open Finset
open scoped Classical

theorem extend (P T x p w e : ℚ) (S : Set ℚ) (h : p=T-P*x) :
    ((1-P)*x-p-w*e∈S) ↔ ∃ v∈S,x=T+w*e+v := by
  constructor
  · intro a
    exact ⟨_,a,by linarith⟩
  rintro ⟨v,hv,u⟩
  rwa [show (1-P)*x-p-w*e=v by linarith]

-- Any new coordinate may encode a whole string of labels. For a single
-- old label compare a fiber with the actual image of the fixed-sign slice.
theorem compare {S T A B : Type} [Nonempty S] (inc : S → T) (old : S → A) (new : T → B)
    (p : S → Prop) (q : T → Prop) (X : Finset S) (Y : Finset T)
    (sub : ∀ x∈X,p x → inc x∈Y ∧ q (inc x))
    (dec : ∀ x∈X,∀ y∈X,new (inc x)=new (inc y) → old x=old y) :
    ((X.filter p).image old).card≤((Y.filter q).image new).card := by
  have k : ∀ a∈(X.filter p).image old,∃ x∈X.filter p,old x=a :=
    fun a ha => mem_image.mp ha
  choose! f hf using k
  apply card_le_card_of_injOn (fun a => new (inc (f a)))
  · intro a ha
    obtain ⟨u,v⟩ := mem_filter.mp (hf a ha).1
    exact mem_image.mpr ⟨_,mem_filter.mpr (sub _ u v),rfl⟩
  intro a ha b hb e
  exact (hf a ha).2.symm.trans ((dec _ (mem_filter.mp (hf a ha).1).1
    _ (mem_filter.mp (hf b hb).1).1 e).trans (hf b hb).2)

theorem noise (p q d e : ℤ) (hp : p=1 ∨ p= -1) (hq : q=1 ∨ q= -1)
    (hd : d=1 ∨ d= -1) (he : e=1 ∨ e= -1) :
    let D := p-2*q+d
    let E := p-2*q+4*e
    (D= -4 ∨ D= -2 ∨ D=0 ∨ D=2 ∨ D=4) ∧
    (E=D-1-4 ∨ E=D-1+4 ∨ E=D+1-4 ∨ E=D+1+4) := by
  dsimp
  omega

theorem recover (p q d e p' q' d' e' : ℤ)
    (hp : p=1 ∨ p= -1) (hq : q=1 ∨ q= -1) (he : e=1 ∨ e= -1)
    (hp' : p'=1 ∨ p'= -1) (hq' : q'=1 ∨ q'= -1) (he' : e'=1 ∨ e'= -1)
    (x : p-2*q+d=p'-2*q'+d') (y : p-2*q+4*e=p'-2*q'+4*e') :
    p=p' ∧ q=q' ∧ d=d' ∧ e=e' := by omega

theorem link (a b c d : ℤ) (ha : a=1 ∨ a= -1) (hb : b=1 ∨ b= -1)
    (hc : c=1 ∨ c= -1) (hd : d=1 ∨ d= -1) (h : a+2*b=c+2*d) :
    a=c ∧ b=d := by omega
end Arity121
