import Check119.Fine121
import Mathlib.Tactic.FieldSimp
open Finset
namespace Blind121

/-- A threshold on integers is one-Lipschitz. -/
theorem step (a x y : ℕ) :
    (Static121.bit x a - Static121.bit y a)^2 ≤ ((x:ℝ)-y)^2 := by
  unfold Static121.bit
  split_ifs with hx hy hy
  · simpa using sq_nonneg ((x:ℝ)-y)
  · have h : (y:ℝ)+1≤x := by exact_mod_cast (show y+1≤x by omega)
    nlinarith
  · have h : (x:ℝ)+1≤y := by exact_mod_cast (show x+1≤y by omega)
    nlinarith
  simpa using sq_nonneg ((x:ℝ)-y)

theorem weightedPairs (S : Finset ℕ) (p f : ℕ → ℝ)
    (hp : ∑ x ∈ S, p x = 1) :
    (∑ x ∈ S, ∑ y ∈ S, p x*p y*(f x-f y)^2) =
      2*((∑ x ∈ S, p x*f x^2) - (∑ x ∈ S, p x*f x)^2) := by
  have e (x y : ℕ) : p x*p y*(f x-f y)^2 =
      p x*f x^2*p y + p x*(p y*f y^2) - 2*(p x*f x)*(p y*f y) := by ring
  simp_rw [e,sum_sub_distrib,sum_add_distrib,← mul_sum,hp,mul_one]
  rw [← sum_mul,← sum_mul,hp,← mul_sum]
  ring

theorem stepVariance (S : Finset ℕ) (p : ℕ → ℝ) (a : ℕ)
    (hp : ∑ x ∈ S, p x = 1) (npos : ∀ x, 0≤p x)
    (q : ℝ) (hq : q=∑ x ∈ S, p x*Static121.bit x a) :
    q*(1-q) ≤ (∑ x ∈ S, p x*(x:ℝ)^2) - (∑ x ∈ S, p x*x)^2 := by
  have sq (x : ℕ) : (Static121.bit x a)^2 = Static121.bit x a := by
    unfold Static121.bit
    split <;> simp
  have h := sum_le_sum (s:=S) (fun x _ => sum_le_sum (s:=S) (fun y _ =>
    mul_le_mul_of_nonneg_left (step a x y) (mul_nonneg (npos x) (npos y))))
  rw [weightedPairs S p (fun x => Static121.bit x a) hp,weightedPairs S p (fun x => (x:ℝ)) hp] at h
  simp_rw [sq,← hq] at h
  linarith

theorem rareMask (s v bad : ℝ) (hs : 1≤s) (hv : v≤s/4)
    (cheb : bad*(s/4)^2≤v) : bad*s ≤ 4 := by
  apply le_of_mul_le_mul_right _ (show 0<s by linarith)
  nlinarith

theorem sparseVariance (r a n s : ℝ) (hr : 0≤r) (ha : 0≤a)
    (hn : 1≤n) (h : a≤s) :
    r*a*(n-a) ≤ r*s*n := by
  calc
    _ ≤ r*a*n := mul_le_mul_of_nonneg_left (by linarith) (mul_nonneg hr ha)
    _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h hr) (by linarith)
end Blind121
