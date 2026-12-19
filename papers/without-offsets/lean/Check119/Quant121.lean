import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
namespace Quant121
open Finset RealInnerProductSpace
theorem variance {ι E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (S : Finset ι) (p : ι → ℝ) (m : ι → E) (v : E)
    (hp : ∑ i∈S,p i=1) (hv : ∑ i∈S,p i • m i=v) :
    ∑ i∈S,p i*‖m i-v‖^2=(∑ i∈S,p i*‖m i‖^2)-‖v‖^2 := by
  have cross : ∑ i∈S,p i*⟪m i,v⟫ = ‖v‖^2 := by
    simp_rw [← real_inner_smul_left]
    rw [←sum_inner,hv,real_inner_self_eq_norm_sq]
  have point (i) : p i*‖m i-v‖^2=p i*‖m i‖^2+p i*‖v‖^2-2*(p i*⟪m i,v⟫) := by
    rw [norm_sub_sq_real]
    ring
  simp_rw [point]
  rw [sum_sub_distrib,sum_add_distrib,←sum_mul,←mul_sum,cross,hp]
  ring

theorem countDist (a m j y w : ℝ) (lo : y≤a) (hi : a<y+1)
    (near : j-1/2≤m ∧ m≤j+1/2)
    (gap : w=0 ∨ (1≤w ∧ (y=j+w ∨ y=j-1-w))) :
    w ≤ 4*(a-m)^2 := by
  rcases gap with h|⟨hw, h|h⟩
  · nlinarith [sq_nonneg (a-m)]
  · have ht : w/2 ≤ a-m := by linarith
    nlinarith [mul_nonneg (sub_nonneg.mpr ht) (show 0≤a-m+w/2 by linarith)]
  · have ht : w/2 ≤ m-a := by linarith
    nlinarith [mul_nonneg (sub_nonneg.mpr ht) (show 0≤m-a+w/2 by linarith)]

theorem noise (H h E d : ℝ) (hH : 0<H)
    (orth : H*d≤H*(3*h)^2) (rounding : E≤4*d) : E≤36*h^2 := by
  nlinarith [le_of_mul_le_mul_left orth hH]

theorem contraction (r l s t e x : ℝ)
    (hr : 0<r) (hs : 0≤s) (hl : 8*l^2 ≤ r^2)
    (hx : x^2=s*t) (inc : r*t≤e) (mix : e≤r*t/2+l*x) :
    2*t≤s := by
  by_contra! bad
  have ht : 0<t := by linarith
  have key : r*t ≤ 2*(l*x) := by linarith
  have up := pow_le_pow_left₀ (mul_pos hr ht).le key 2
  rw [mul_pow,mul_pow,mul_pow,hx] at up
  have u := mul_le_mul_of_nonneg_right hl (mul_nonneg hs ht.le)
  have v := mul_lt_mul_of_pos_left bad (mul_pos (pow_pos hr 2) ht)
  nlinarith

theorem start (s N h r D : ℝ) (hN : 0<N) (hd : 0<D)
    (hr : 0<r) (many : 72≤r^2) (errors : r*s≤36*h^2)
    (size : h^2*D ≤ N) : 2*D*s ≤ r*N := by
  apply le_of_mul_le_mul_left _ hr
  nlinarith [mul_le_mul_of_nonneg_right many hN.le,
    mul_le_mul_of_nonneg_left errors hd.le]

theorem threshold (u h j : ℕ) (hj : 0<j) (jh : j<h) :
    h-j<h ∧ (u/h < (u+(h-j))/h ↔ j≤u%h) := by
  have hh : 0<h := by omega
  rw [Nat.lt_div_iff_mul_lt hh]
  have := Nat.mod_add_div u h
  rw [Nat.mul_comm (u/h)] 
  omega

theorem findOnes (b h a c : ℕ) (sum : b≤a+c) (small : 2*h≤b+1) :
    h≤a ∨ h≤c := by omega

theorem remove (x h : ℕ) (le : x≤h) (hh : 0<h) :
    (h-x)/h=0 ↔ 0<x := by rw [Nat.div_eq_zero_iff_lt hh];omega

end Quant121
