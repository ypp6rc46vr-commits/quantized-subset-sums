import Check119.Static121
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
open Finset
namespace Fine121

theorem weight (n s a : ℕ) (hs : 8*s≤n) (ha : n≤4*a) : n-s ≤ 8*(a-s) := by omega

theorem refBias (C h a b : ℝ) (ha : 0<a) (hc : 0<C)
    (many : C*h^2 ≤ 8*a) (period : |b| *(2*a) ≤ h^2) :
    |b| *C ≤ 4 := by
  apply le_of_mul_le_mul_right _ ha
  nlinarith [mul_le_mul_of_nonneg_right period hc.le]

theorem mixing (H u v common e : ℝ) (eq : 2*u=H*v+common)
    (ortho : common=0) : 2*(u+e)-H*v=2*e := by linarith

theorem pivotal (y j a z m : ℝ) (hit : y=a-1) :
    (z-m)-(a-m) = ((z-m)-(y-(m-j/2)))+j/2-1 := by linarith

theorem missed (u a : ℕ) (p : ℝ) (h : 0<a) :
    p/2*Static121.bit (u+1) a - p/2*Static121.bit u a =
      p/2*(if u=a-1 then (1:ℝ) else 0) := Static121.influence u a p h

theorem markovScale (N R q B fail : ℝ) (h : fail*(R/32) ≤ N*q)
    (hR : 0<R) (corr : N*q ≤ R*B) : fail ≤ 32*B := by
  apply le_of_mul_le_mul_right _ hR
  linarith

theorem lossExample (N R q : ℝ) (big : R<N) (pos : 0<q) : R*q < N*q :=
  mul_lt_mul_of_pos_right big pos

theorem totalCost (a b l c : ℝ) (ha : 0≤a) (hb : 0≤b)
    (ratio : c≤2*l) :
    (a+b)*(1+c) ≤ a*(1+2*l)+b*(1+2*l) := by
  nlinarith [mul_le_mul_of_nonneg_left ratio (add_nonneg ha hb)]

/-- Summing binary threshold entropies, each t contributes at most once
    to a fixed displacement s. Only the residue of -s is needed. -/
theorem thresholdSum (T J S : Finset ℤ) (h : ℤ) (hh : 0<h)
    (p f : ℤ → ℝ) (hp : ∀ t, 0 ≤ p t) (hf : ∀ s, 0 ≤ f s)
    (B : ℝ) (cover : ∀ t ∈ T, ∀ j ∈ J, j*h-t ∈ S)
    (residue : ∀ s ∈ S, (∑ t ∈ T with h ∣ t+s, p t) ≤ B) :
    (∑ t ∈ T, ∑ j ∈ J, p t * f (j*h-t)) ≤ B * ∑ s ∈ S, f s := by
  let g : ℤ × ℤ → ℤ := fun x => x.2*h-x.1
  have cov : ∀ x ∈ T ×ˢ J, g x ∈ S := fun x hx =>
    cover x.1 (mem_product.mp hx).1 x.2 (mem_product.mp hx).2
  rw [← sum_product' T J (fun t j => p t * f (j*h-t)),
    ← sum_fiberwise_of_maps_to cov, mul_sum]
  apply sum_le_sum
  intro s hs
  let U := (T ×ˢ J).filter (fun x => g x=s)
  have inj : Set.InjOn Prod.fst (↑U : Set (ℤ × ℤ)) := by
    intro x hx y hy hxy
    have h1 : x.2*h-x.1=s := (mem_filter.mp hx).2
    have h2 : y.2*h-y.1=s := (mem_filter.mp hy).2
    exact Prod.ext hxy (mul_right_cancel₀ hh.ne' (by linarith))
  have sub : U.image Prod.fst ⊆ T.filter (fun t => h ∣ t+s) := by
    intro t ht
    obtain ⟨x,hx,rfl⟩ := mem_image.mp ht
    have h1 : x.2*h-x.1=s := (mem_filter.mp hx).2
    exact mem_filter.mpr ⟨(mem_product.mp (mem_filter.mp hx).1).1,
      x.2,by rw [mul_comm];linarith⟩
  calc
    _ = (∑ x ∈ U, p x.1) * f s := by
      rw [sum_mul]
      exact sum_congr rfl fun x hx => congrArg (fun k => p x.1 * f k) (mem_filter.mp hx).2
    _ ≤ B * f s := by
      apply mul_le_mul_of_nonneg_right _ (hf s)
      rw [← sum_image inj]
      exact (sum_le_sum_of_subset_of_nonneg sub (fun i _ _ => hp i)).trans (residue s hs)

theorem entropyBarrier (bits rows per cap : ℝ) (hr : 0 ≤ rows)
    (need : bits ≤ rows*per) (bound : per ≤ cap) : bits ≤ rows*cap :=
  need.trans (mul_le_mul_of_nonneg_left bound hr)

/-- One side of the binomial mode, indexed by distance. -/
theorem residueSide (U : Finset ℕ) (h : ℕ) (p : ℕ → ℝ)
    (dec : Antitone p) (peak : 0 ≤ p 0) (total : ∀ V : Finset ℕ, ∑ t ∈ V, p t ≤ 1)
    (sep : ∀ t ∈ U, ∀ u ∈ U, t < u → t+h ≤ u) :
    (∑ t ∈ U, p t) * h ≤ p 0 * h + 1 := by
  let L := U.filter (fun t => t<h)
  let R := U.filter (fun t => ¬t<h)
  have small : L.card ≤ 1 := by
    apply card_le_one.mpr
    intro t ht u hu
    obtain ⟨ht,lt⟩ := mem_filter.mp ht
    obtain ⟨hu,lu⟩ := mem_filter.mp hu
    rcases lt_trichotomy t u with h1|h1|h1
    · have := sep t ht u hu h1
      omega
    · exact h1
    have := sep u hu t ht h1
    omega
  have low : ∑ t ∈ L, p t ≤ p 0 := by
    have bound := sum_le_card_nsmul L p (p 0) (fun i _ => dec (Nat.zero_le i))
    rw [nsmul_eq_mul] at bound
    have sm : (L.card : ℝ) ≤ 1 := by exact_mod_cast small
    nlinarith
  let f : ℕ × ℕ → ℕ := fun x => x.1-x.2
  have inj : Set.InjOn f (↑(R ×ˢ range h) : Set (ℕ × ℕ)) := by
    rintro ⟨t,i⟩ ht ⟨u,j⟩ hu eq
    obtain ⟨ht,hi⟩ := mem_product.mp ht
    obtain ⟨hu,hj⟩ := mem_product.mp hu
    obtain ⟨ht,lt⟩ := mem_filter.mp ht
    obtain ⟨hu,lu⟩ := mem_filter.mp hu
    simp only [mem_range] at hi hj
    change t-i=u-j at eq
    rcases lt_trichotomy t u with h1|h1|h1
    · have := sep t ht u hu h1
      omega
    · exact Prod.ext h1 (show i=j by omega)
    have := sep u hu t ht h1
    omega
  have high : (∑ t ∈ R, p t)*h ≤ 1 := by
    apply le_trans _ (total ((R ×ˢ range h).image f))
    rw [sum_image inj, sum_product, sum_mul]
    apply sum_le_sum
    intro t _
    calc
      _ = ∑ _i ∈ range h, p t := by rw [sum_const, card_range, nsmul_eq_mul, mul_comm]
      _ ≤ _ := sum_le_sum fun _ _ => dec (Nat.sub_le _ _)
  rw [← sum_filter_add_sum_filter_not U (fun t => t<h) p,add_mul]
  exact add_le_add (mul_le_mul_of_nonneg_right low (Nat.cast_nonneg _)) high
end Fine121
