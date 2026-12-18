import Check119.BinEntropy126
namespace BinTree126
open Finset Real RealInnerProductSpace
noncomputable section
def G (u : ℝ) := (1+u)*log (1+u) - u*log u

-- All logarithms in this module are natural. The manuscript statements
-- follow by dividing the log inequalities by log 2.
theorem binomial (t k : ℕ) (u : ℝ) (hu : 0 ≤ u) (hk : (k:ℝ) ≤ t*u) :
    ((t+k).choose t:ℝ) ≤ exp (t*G u) := by
  rcases hu.eq_or_lt with e|p
  · subst u
    have z : k = 0 := by simpa using hk
    simp [z,G]
  let a := (1+u)⁻¹
  let b := u/(1+u)
  have pa : 0 < a := by unfold a; positivity
  have pb : 0 < b := by unfold b; positivity
  have ab : a+b=1 := by unfold a b;field_simp
  have term : a^t*b^k*((t+k).choose t:ℝ) ≤ 1 := by
    have e := single_le_sum (s:=range (t+k+1)) (a:=t)
      (f:=fun i => a^i*b^(t+k-i)*((t+k).choose i:ℝ)) (fun _ _ => by positivity)
      (mem_range.mpr (by omega))
    dsimp only at e
    rw [← add_pow,ab,one_pow,show t+k-t=k by omega] at e
    exact e
  have pl : 0 ≤ log (1+u)-log u := sub_nonneg.mpr (log_le_log p (by linarith))
  calc
    _ ≤ (a^t*b^k)⁻¹ := by
      rw [← one_div,le_div_iff₀ (by positivity),mul_comm]; exact term
    _ = exp (t*log (1+u)+k*(log (1+u)-log u)) := by
      rw [exp_add,exp_nat_mul,exp_nat_mul,exp_sub,exp_log p,exp_log (by positivity)]
      unfold a b
      rw [mul_inv,← inv_pow,inv_inv,← inv_pow,inv_div]
    _ ≤ _ := by
      rw [exp_le_exp]
      unfold G
      nlinarith only [mul_le_mul_of_nonneg_right hk pl]

theorem coarseLog (L t : ℕ) (K : ℝ) (ht : 0<t) (hK : 0≤K)
    (h : L ≤ 2^t * (t+⌊4*K⌋₊).choose t) :
    (L:ℝ) ≤ exp (t*(log 2 + G (4*K/t))) := by
  have pt : 0 < (t:ℝ) := by exact_mod_cast ht
  have m : (⌊4*K⌋₊:ℝ) ≤ (t:ℝ)*(4*K/t) := by
    rw [mul_div_cancel₀ _ pt.ne']
    exact Nat.floor_le (by positivity)
  rw [mul_add,exp_add,exp_nat_mul,exp_log (by norm_num : (0:ℝ)<2)]
  have l : (L:ℝ) ≤ (2:ℝ)^t * ((t+⌊4*K⌋₊).choose t:ℝ) := by exact_mod_cast h
  exact l.trans (mul_le_mul_of_nonneg_left (binomial t _ _ (by positivity) m) (by positivity))
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

theorem both {ι : Type*} [Fintype ι] (t : ℕ) (ht : 0<t) (A R h : ℝ) (ph : 0 < h)
    (x : ι → E) (a : ι → ℕ → E) (b c : ι → ℕ → ℝ)
    (hx : ∀ l, ‖x l‖ ≤ R)
    (ok : ∀ l i, i<t → ‖a l i‖ ≤ A ∧ h ≤ b l i)
    (split : ∀ l m, l ≠ m → ∃ i < t,
      ⌊(⟪a l i,x l⟫+c l i)/b l i⌋ ≠ ⌊(⟪a m i,x m⟫+c m i)/b m i⌋ ∧
      (∀ j ≤ i, a l j = a m j ∧ b l j = b m j ∧ c l j = c m j) ∧
      (∀ j < i, ⌊(⟪a l j,x l⟫+c l j)/b l j⌋ = ⌊(⟪a m j,x m⟫+c m j)/b m j⌋)) :

    let K := A^2*R^2/h^2
    ((Fintype.card ι:ℝ) ≤ (√(2*π*exp 1*((1+√(K/t))^2+1/12)))^t) ∧
    (Fintype.card ι ≤ 2^t * (t+⌊4*K⌋₊).choose t) ∧
    ((Fintype.card ι:ℝ) ≤ exp (t*(log 2 + G (4*K/t)))) := by
  have u := Bins126.transcript t A R h ph x a b c hx ok split
  exact ⟨BinEntropy126.transcript t ht A R h ph x a b c hx ok split,
    u, coarseLog _ _ _ ht (by positivity) u⟩
end
end BinTree126
