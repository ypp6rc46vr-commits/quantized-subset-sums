import Check119.Bins126
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.Tactic.Positivity
namespace BinEntropy126
open Bins126 MeasureTheory Real Finset RealInnerProductSpace
noncomputable section

-- Integrate a tangent minorant of the exponential over a centered unit interval.
theorem cell (z b : ℝ) : exp (-b*(z^2+1/12)) ≤
    ∫ x in Set.Ioc (z-1/2) (z+1/2), exp (-b*x^2) := by
  let v := -b*(z^2+1/12)
  have h : z-1/2 ≤ z+1/2 := by linarith
  rw [← intervalIntegral.integral_of_le h]
  let f := fun x : ℝ => exp v * ((1-v)- b*x^2)
  have mono (x : ℝ) (_ : x ∈ Set.Icc (z-1/2) (z+1/2)) :
      f x ≤ exp (-b*x^2) := by
    have hs := mul_le_mul_of_nonneg_left (add_one_le_exp (-b*x^2-v)) (exp_pos v).le
    rw [← exp_add,show v+(-b*x^2-v) = -b*x^2 by ring] at hs
    unfold f; rw [show 1-v-b*x^2= -b*x^2-v+1 by ring]; exact hs
  have a : ∫ x in z-1/2..z+1/2, f x = exp v := by
    unfold f
    rw [intervalIntegral.integral_const_mul,intervalIntegral.integral_sub,
        intervalIntegral.integral_const,intervalIntegral.integral_const_mul,integral_pow,smul_eq_mul]
    · dsimp [v];ring
    · exact continuous_const.intervalIntegrable _ _
    · exact (by fun_prop : Continuous (fun x : ℝ => b*x^2)).intervalIntegrable _ _
  exact a.ge.trans (intervalIntegral.integral_mono_on h
    (Continuous.intervalIntegrable (by unfold f;fun_prop) _ _)
    (Continuous.intervalIntegrable (by fun_prop) _ _) mono)

theorem cells (T : Finset ℤ) (b : ℝ) (hb : 0 < b) :
    (∑ z ∈ T, exp (-b*((z:ℝ)^2+1/12))) ≤ √(π/b) := by
  let J := fun z : ℤ => Set.Ioc ((z:ℝ)-1/2) ((z:ℝ)+1/2)
  have dj : (T : Set ℤ).PairwiseDisjoint J := by
    intro i _ j _ ne
    apply Set.disjoint_left.mpr
    intro x hx hy
    obtain ⟨u,v⟩ := hx
    obtain ⟨s,t⟩ := hy
    rcases ne.lt_or_gt with l|l
    · have : (i:ℝ)+1 ≤ j := by exact_mod_cast (show i+1 ≤ j by omega)
      linarith
    · have : (j:ℝ)+1 ≤ i := by exact_mod_cast (show j+1 ≤ i by omega)
      linarith
  have integ := integrable_exp_neg_mul_sq hb
  refine (sum_le_sum (s := T) fun z _ => cell z b).trans ?_
  rw [← integral_biUnion_finset T (s := J) (fun _ _ => measurableSet_Ioc) dj
    (fun _ _ => integ.integrableOn), ← integral_gaussian b]
  exact setIntegral_le_integral integ (Filter.Eventually.of_forall fun _ => (exp_pos _).le)

theorem count {ι : Type*} [Fintype ι] {t : ℕ} (code : ι → Fin t → ℤ)
    (inj : Function.Injective code) (b V : ℝ) (hb : 0<b)
    (energy : ∀ l, (∑ i, ((code l i:ℝ)^2+1/12)) ≤ t*V) :
    (Fintype.card ι:ℝ) ≤ (exp (b*V)*√(π/b))^t := by
  classical
  let T := fun i => univ.image (fun l => code l i)
  let f := fun (_ : Fin t) (z : ℤ) => exp (-b*((z:ℝ)^2+1/12))
  have mem : univ.image code ⊆ Fintype.piFinset T := by
    intro u hu
    obtain ⟨l,_,rfl⟩ := mem_image.mp hu
    exact Fintype.mem_piFinset.mpr fun i => mem_image_of_mem _ (mem_univ l)
  have a : (Fintype.card ι:ℝ) * exp (-b*(t*V)) ≤ (√(π/b))^t := by
    calc
      _ = ∑ _ : ι, exp (-b*(t*V)) := by simp
      _ ≤ ∑ l : ι, ∏ i, f i (code l i) := by
        apply sum_le_sum
        intro l _
        dsimp only [f]
        rw [← Real.exp_sum, ← mul_sum]
        exact exp_le_exp.mpr (mul_le_mul_of_nonpos_left (energy l) (by linarith))
      _ = ∑ u ∈ univ.image code, ∏ i, f i (u i) := by rw [sum_image inj.injOn]
      _ ≤ ∑ u ∈ Fintype.piFinset T, ∏ i, f i (u i) :=
          sum_le_sum_of_subset_of_nonneg mem fun _ _ _ => prod_nonneg fun _ _ => (exp_pos _).le
      _ = ∏ i, ∑ z ∈ T i, f i z := (prod_univ_sum T f).symm
      _ ≤ ∏ _i : Fin t, √(π/b) :=
          prod_le_prod (fun _ _ => sum_nonneg fun _ _ => (exp_pos _).le) fun i _ => cells _ _ hb
      _ = _ := by simp
  rw [show -b*(t*V) = -((t:ℝ)*(b*V)) by ring,exp_neg,exp_nat_mul,← div_eq_mul_inv] at a
  rw [mul_pow,mul_comm]
  exact (div_le_iff₀ (by positivity)).mp a

theorem optimum {ι : Type*} [Fintype ι] {t : ℕ} (code : ι → Fin t → ℤ)
    (inj : Function.Injective code) (V : ℝ) (hv : 0<V)
    (energy : ∀ l, (∑ i, ((code l i:ℝ)^2+1/12)) ≤ t*V) :
    (Fintype.card ι:ℝ) ≤ (√(2*π*exp 1*V))^t := by
  let b := 1/(2*V)
  have hb : 0<b := by unfold b; positivity
  refine (count code inj b V hb energy).trans_eq ?_
  rw [show b*V = 1/2 by dsimp [b];field_simp]
  have e : (exp (1/2)*√(π/b))^2 = (√(2*π*exp 1*V))^2 := by
    rw [mul_pow,← exp_nat_mul,sq_sqrt (by positivity),sq_sqrt (by positivity)]
    norm_num
    unfold b
    field_simp
  rw [(sq_eq_sq₀ (by positivity) (by positivity)).mp e]

theorem floorShift (y : ℤ) (p : ℝ) :
    (((y-⌊p⌋:ℤ):ℝ))^2 ≤ (1+|shift p y|)^2 := by
  have a := Int.floor_le p
  have b := Int.lt_floor_add_one p
  rw [← sq_abs (((y-⌊p⌋:ℤ):ℝ))]
  apply pow_le_pow_left₀ (abs_nonneg _)
  push_cast
  apply abs_le.mpr
  have d := le_abs_self (shift p y)
  have e := neg_le_abs (shift p y)
  unfold shift at *
  split_ifs at * <;> constructor <;> linarith

theorem energyBound (t : ℕ) (p : ℕ → ℝ) (y : ℕ → ℤ)
    (K : ℝ) (hk : 0 ≤ K) (ht : 0<t)
    (bd : ∑ i ∈ range t, shift (p i) (y i)^2 ≤ K) :
    (∑ i : Fin t, (((y i-⌊p i⌋:ℤ):ℝ)^2+1/12)) ≤
      t*((1+√(K/t))^2+1/12) := by
  have pt : 0 < (t:ℝ) := by exact_mod_cast ht
  let f := fun i : Fin t => |shift (p i) (y i)|
  have sq : ∑ i, f i ^ 2 ≤ K := by
    rw [← Fin.sum_univ_eq_sum_range] at bd
    simpa [f,sq_abs] using bd
  have cs := sum_mul_sq_le_sq_mul_sq (univ : Finset (Fin t)) (fun _ => (1:ℝ)) f
  simp only [one_mul,one_pow,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,mul_one] at cs
  have eq : (t:ℝ) * (√(K/t))^2 = K := by
    rw [sq_sqrt (by positivity)];field_simp
  have sm : ∑ i, f i ≤ t*√(K/t) := by
    have h : (∑ i,f i)^2 ≤ ((t:ℝ)*√(K/t))^2 := by
      rw [mul_pow]
      nlinarith only [cs,mul_le_mul_of_nonneg_left sq pt.le,congrArg ((t:ℝ)*·) eq]
    exact le_of_sq_le_sq h (by positivity)
  calc
    _ ≤ ∑ i : Fin t, (1 + 2*f i + f i^2 + 1/12) := by
      refine sum_le_sum fun i _ => ?_
      dsimp [f]
      nlinarith only [floorShift (y i) (p i)]
    _ ≤ _ := by
      rw [sum_add_distrib,sum_add_distrib,sum_add_distrib,← mul_sum]
      simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
      nlinarith only [eq,sm,sq]
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

theorem gaussian {ι : Type*} [Fintype ι] (t : ℕ) (ht : 0<t) (A R : ℝ)
    (x : ι → E) (a : ι → ℕ → E) (c : ι → ℕ → ℝ) (y : ι → ℕ → ℤ)
    (hx : ∀ l, ‖x l‖ ≤ R)
    (ok : ∀ l i, i<t → ‖a l i‖ ≤ A ∧ (y l i:ℝ) ≤ ⟪x l,a l i⟫+c l i ∧
      ⟪x l,a l i⟫+c l i < y l i + 1)
    (split : ∀ l m, l ≠ m → ∃ i < t, y l i ≠ y m i ∧
      (∀ j ≤ i, a l j = a m j ∧ c l j = c m j) ∧ (∀ j < i, y l j = y m j)) :
    (Fintype.card ι : ℝ) ≤ (√(2*π*exp 1*((1+√(A^2*R^2/t))^2+1/12)))^t := by
  let p := fun l => Bins126.pred (a l) (c l) (y l)
  let code := fun l (i : Fin t) => y l i - ⌊p l i⌋
  have inj : Function.Injective code := by
    intro l m eq
    by_contra ne
    obtain ⟨i,it,diff,same,old⟩ := split l m ne
    have st := history (a l) (a m) (c l) (c m) (y l) (y m) i
      (fun r hr => ⟨(same r hr.le).1,(same r hr.le).2,old r hr⟩)
    have u : y l i - ⌊p l i⌋ = y m i - ⌊p m i⌋ := congrFun eq ⟨i,it⟩
    dsimp only [p,Bins126.pred] at u
    rw [st,(same i le_rfl).1,(same i le_rfl).2] at u
    exact diff (sub_left_inj.mp u)
  exact optimum code inj _ (by positivity) fun l =>
    energyBound t (p l) (y l) _ (by positivity) ht
      (budget (x l) (a l) (c l) (y l) A R (hx l) t (ok l))

theorem transcript {ι : Type*} [Fintype ι] (t : ℕ) (ht : 0<t) (A R h : ℝ) (ph : 0 < h)
    (x : ι → E) (a : ι → ℕ → E) (b c : ι → ℕ → ℝ)
    (hx : ∀ l, ‖x l‖ ≤ R)
    (ok : ∀ l i, i<t → ‖a l i‖ ≤ A ∧ h ≤ b l i)
    (split : ∀ l m, l ≠ m → ∃ i < t,
      ⌊(⟪a l i,x l⟫+c l i)/b l i⌋ ≠ ⌊(⟪a m i,x m⟫+c m i)/b m i⌋ ∧
      (∀ j ≤ i, a l j = a m j ∧ b l j = b m j ∧ c l j = c m j) ∧
      (∀ j < i, ⌊(⟪a l j,x l⟫+c l j)/b l j⌋ = ⌊(⟪a m j,x m⟫+c m j)/b m j⌋)) :
    (Fintype.card ι : ℝ) ≤ (√(2*π*exp 1*((1+√(A^2*R^2/h^2/t))^2+1/12)))^t := by
  rw [show A^2*R^2/h^2=(A/h)^2*R^2 by ring]
  apply gaussian t ht (A/h) R x (fun l i => (b l i)⁻¹ • a l i) (fun l i => c l i/b l i)
    (fun l i => ⌊(⟪a l i,x l⟫+c l i)/b l i⌋) hx
  · intro l i hi
    obtain ⟨ha,hb⟩ := ok l i hi
    have pb := ph.trans_le hb
    have e : ⟪x l,(b l i)⁻¹ • a l i⟫ + c l i/b l i = (⟪a l i,x l⟫+c l i)/b l i := by
      rw [real_inner_smul_right,real_inner_comm];ring
    rw [e]
    refine ⟨?_,Int.floor_le _,Int.lt_floor_add_one _⟩
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr pb),← div_eq_inv_mul]
    exact (div_le_div_of_nonneg_right ha pb.le).trans (div_le_div_of_nonneg_left ((norm_nonneg _).trans ha) ph hb)
  · intro l m ne
    obtain ⟨i,it,di,ag,prev⟩ := split l m ne
    exact ⟨i,it,di,fun j hj => by obtain ⟨r,s,u⟩ := ag j hj; rw [r,s,u]; simp,prev⟩
end
end BinEntropy126
