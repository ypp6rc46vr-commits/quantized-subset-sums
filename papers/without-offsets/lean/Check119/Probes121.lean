import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.Tactic.FieldSimp
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

namespace Probes121
open MeasureTheory RealInnerProductSpace Finset
open scoped ENNReal
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable [FiniteDimensional ℝ E] {t : ℕ}
noncomputable section

def past (a : Fin t → E) (i : Fin t) : Submodule ℝ E :=
  Submodule.span ℝ (a '' Set.Iio i)

def u (a : Fin t → E) (i : Fin t) := a i - (past a i).starProjection (a i)

theorem proj (a : Fin t → E) (i : Fin t) :
    (past a i).starProjection (a i) ∈ past a i :=
  ((past a i).orthogonalProjection (a i)).property

theorem perp (a : Fin t → E) (i : Fin t) (y : E) (hy : y∈past a i) :
    ⟪u a i,y⟫=0 :=
  ((past a i).mem_orthogonal' _).mp
    (Submodule.sub_starProjection_mem_orthogonal (a i)) y hy

theorem earlier (a : Fin t → E) {i j : Fin t} (h : i<j) :
    ⟪u a j,u a i⟫=0 := by
  have le : past a i ≤ past a j :=
    Submodule.span_mono (Set.image_mono (Set.Iio_subset_Iio h.le))
  exact perp _ _ _ ((past a j).sub_mem
    (Submodule.subset_span ⟨i,h,rfl⟩) (le (proj a i)))

theorem shorter (a : Fin t → E) (i : Fin t) : ‖u a i‖ ≤ ‖a i‖ := by
  have h := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _ (perp a i _ (proj a i))
  rw [show u a i + (past a i).starProjection (a i) = a i from sub_add_cancel _ _] at h
  nlinarith [norm_nonneg (a i),sq_nonneg ‖(past a i).starProjection (a i)‖]

theorem energy (a : Fin t → E) (x : E) (A : ℝ) (ha : ∀ i, ‖a i‖ ≤ A) :
    ∑ i, ⟪u a i,x⟫^2 ≤ (A*‖x‖)^2 := by
  let z := fun i => ⟪u a i,x⟫
  let v := ∑ i,z i • u a i
  let B := ∑ i,z i ^ 2
  have vx : ⟪v,x⟫ = B := by simp [v,B,sum_inner,real_inner_smul_left,z,sq]
  have vv : ‖v‖^2 ≤ B*A^2 := by
    rw [←real_inner_self_eq_norm_sq]
    unfold v B
    rw [sum_inner,Finset.sum_mul]
    apply sum_le_sum
    intro i _
    rw [real_inner_smul_left,inner_sum,sum_eq_single i]
    · rw [real_inner_smul_right,real_inner_self_eq_norm_sq,←mul_assoc,←sq]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _)
        ((shorter a i).trans (ha i)) 2) (sq_nonneg _)
    · intro j _ h
      rw [real_inner_smul_right]
      rcases lt_or_gt_of_ne h with h|h
      · rw [earlier a h,mul_zero]
      · rw [real_inner_comm,earlier a h,mul_zero]
    · simp
  have bnd : B ≤ ‖v‖*‖x‖ := by
    rw [←vx]
    exact (le_abs_self _).trans (abs_real_inner_le_norm _ _)
  change B ≤ _
  by_contra! h
  have bp : 0<B := (sq_nonneg _).trans_lt h
  have hh := pow_le_pow_left₀ bp.le bnd 2
  rw [mul_pow] at hh
  have ht := hh.trans (mul_le_mul_of_nonneg_right vv (sq_nonneg _))
  rw [mul_pow] at h
  nlinarith [mul_lt_mul_of_pos_left h bp]

theorem branch (a b : Fin t → E) (x y : E) (i : Fin t)
    (same : ∀ j ≤ i, a j=b j)
    (hist : ∀ j < i, ⟪a j,x⟫=⟪b j,y⟫)
    (diff : 1 ≤ |⟪a i,x⟫-⟪b i,y⟫|) :
    1 ≤ |⟪u a i,x⟫-⟪u b i,y⟫| := by
  have ps : past a i = past b i := by
    unfold past
    rw [Set.EqOn.image_eq (s:=Set.Iio i) (f₁:=a) (f₂:=b) (fun j hj => same j (le_of_lt hj))]
  have agree : ∀ v∈past a i, ⟪v,x⟫=⟪v,y⟫ := by
    intro v hv
    induction hv using Submodule.span_induction with
    | mem z hz =>
      obtain ⟨j,hj,rfl⟩ := hz
      exact (hist j hj).trans (by rw [same j (le_of_lt hj)])
    | zero => simp
    | add v w _ _ h k => rw [inner_add_left,inner_add_left,h,k]
    | smul c v _ h => rw [real_inner_smul_left,real_inner_smul_left,h]
  unfold u
  rw [inner_sub_left,inner_sub_left,agree _ (proj a i),ps,same i le_rfl,sub_sub_sub_cancel_right]
  rwa [same i le_rfl] at diff

abbrev Z (n : ℕ) := EuclideanSpace ℝ (Fin n)

def box (z : Z t) : Set (Z t) :=
  WithLp.ofLp ⁻¹' (Set.univ.pi fun i => Set.Ico (z i-1/2) (z i+1/2))

theorem unitBox (z : Z t) : MeasurableSet (box z) ∧ volume (box z) = 1 := by
  have m : MeasurableSet (Set.univ.pi fun i => Set.Ico (z i-1/2) (z i+1/2)) :=
    MeasurableSet.pi Set.countable_univ (fun _ _ => measurableSet_Ico)
  unfold box
  refine ⟨m.preimage (PiLp.volume_preserving_ofLp _).measurable,?_⟩
  rw [(PiLp.volume_preserving_ofLp _).measure_preimage m.nullMeasurableSet,
    Real.volume_pi_Ico]
  apply Finset.prod_eq_one
  intro i _
  rw [show z i+1/2-(z i-1/2)=1 by ring,ENNReal.ofReal_one]

theorem halfRadius (z x : Z t) (hx : x ∈ box z) : ‖x-z‖ ≤ Real.sqrt t / 2 := by
  have h : ‖x-z‖^2 ≤ ∑ _i : Fin t,(1/2:ℝ)^2 := by
    rw [EuclideanSpace.norm_sq_eq]
    apply sum_le_sum
    intro i _
    have p : z i-1/2 ≤ x i ∧ x i < z i+1/2 := hx i (Set.mem_univ i)
    rw [PiLp.sub_apply, Real.norm_eq_abs,sq_abs]
    nlinarith [mul_nonneg (sub_nonneg.mpr p.1) (sub_nonneg.mpr p.2.le)]
  rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at h
  nlinarith [Real.sq_sqrt (Nat.cast_nonneg (α:=ℝ) t),Real.sqrt_nonneg (t:ℝ)]

theorem apart (v w : Z t) (i : Fin t) (gap : 1 ≤ |v i-w i|) :
    Disjoint (box v) (box w) := by
  rw [Set.disjoint_left]
  intro x hx hy
  have hv : v i-1/2 ≤ x i ∧ x i < v i+1/2 := hx i (Set.mem_univ i)
  have hw : w i-1/2 ≤ x i ∧ x i < w i+1/2 := hy i (Set.mem_univ i)
  exact (not_lt_of_ge gap) (abs_lt.mpr ⟨by linarith,by linarith⟩)

theorem packing {ι : Type*} [Fintype ι] (z : ι → Z t) (B : ℝ)
    (rad : ∀ l, ‖z l‖ ≤ B) (sep : ∀ l k, l ≠ k → ∃ i, 1 ≤ |z l i-z k i|) :
    (Fintype.card ι : ℝ≥0∞) ≤ volume (Metric.closedBall (0 : Z t) (B+Real.sqrt t/2)) := by
  classical
  have dis : Pairwise (Function.onFun Disjoint fun l => box (z l)) := by
    intro l k h
    obtain ⟨i,hi⟩ := sep l k h
    exact apart _ _ i hi
  have sub : (⋃ l, box (z l)) ⊆ Metric.closedBall (0 : Z t) (B+Real.sqrt t/2) := by
    intro x hx
    obtain ⟨l,hl⟩ := Set.mem_iUnion.mp hx
    rw [Metric.mem_closedBall,dist_zero_right]
    have ht := norm_add_le (z l) (x-z l)
    rw [add_sub_cancel] at ht
    exact ht.trans (add_le_add (rad l) (halfRadius _ _ hl))
  have h := measure_mono (μ:=volume) sub
  rw [measure_iUnion dis (fun i => (unitBox (z i)).1),tsum_fintype] at h
  simpa [(fun i => (unitBox (z i)).2)] using h

theorem leafBound {ι : Type*} [Fintype ι] (x : ι → E) (a : ι → Fin t → E) (A R : ℝ)
    (hA : 0 ≤ A) (ha : ∀ l i, ‖a l i‖ ≤ A) (hx : ∀ l, ‖x l‖ ≤ R)
    (h : ∀ l k, l ≠ k → ∃ i, (∀ j ≤ i, a l j = a k j) ∧
      (∀ j < i, ⟪a l j,x l⟫ = ⟪a k j,x k⟫) ∧
      1 ≤ |⟪a l i,x l⟫-⟪a k i,x k⟫|) :
    (Fintype.card ι : ℝ≥0∞) ≤ volume (Metric.closedBall (0 : Z t) (A*R+Real.sqrt t/2)) := by
  let z : ι → Z t := fun l => WithLp.toLp 2 (fun i => ⟪u (a l) i,x l⟫)
  apply packing z
  · intro l
    apply le_trans _ (mul_le_mul_of_nonneg_left (hx l) hA)
    have en : ‖z l‖^2 ≤ (A*‖x l‖)^2 := by
      rw [EuclideanSpace.norm_sq_eq]
      simp only [Real.norm_eq_abs, sq_abs]
      exact energy _ _ A (ha l)
    nlinarith [mul_nonneg hA (norm_nonneg (x l))]
  · intro l k hl
    obtain ⟨i,h1,h2,h3⟩ := h l k hl
    exact ⟨i,branch _ _ _ _ i h1 h2 h3⟩

open Real
theorem gaussian (b : ℝ) (n : ℕ) :
    (∫ x : Z n, exp (-b*‖x‖^2)) = (√(π/b))^n := by
  let f := fun (i : Fin n) (x : ℝ) => exp (-b*x^2)
  have h := integral_fintype_prod_eq_prod (E:=fun _ : Fin n => ℝ)
    (μ:= fun _ => volume) f
  change (∫ x : Fin n → ℝ, ∏ i, f i (x i)) = ∏ i, ∫ x : ℝ, f i x at h
  rw [← (EuclideanSpace.volume_preserving_measurableEquiv (Fin n)).integral_comp
    (EuclideanSpace.measurableEquiv (Fin n)).measurableEmbedding
    (fun x => ∏ i, f i (x i))] at h
  simp only [f,integral_gaussian,prod_const,card_univ,Fintype.card_fin] at h
  rw [←h]
  apply integral_congr_ae
  filter_upwards with x
  rw [EuclideanSpace.norm_sq_eq,Finset.mul_sum,exp_sum]
  simp only [Real.norm_eq_abs,sq_abs]
  rfl

theorem gaussMajorant (b s : ℝ) (hb : 0<b) (n : ℕ) :
    volume.real (Metric.closedBall (0 : Z n) s) ≤ exp (b*s^2)*(√(π/b))^n := by
  let F := fun x : Z n => exp (b*s^2)*exp (-b*‖x‖^2)
  have val : (∫ x,F x) = exp (b*s^2)*(√(π/b))^n := by
    unfold F
    rw [integral_const_mul,gaussian]
  have hf : Integrable F := by
    by_contra h
    have pos : 0 < exp (b*s^2)*(√(π/b))^n := by positivity
    exact pos.ne' (val.symm.trans (integral_undef h))
  rw [←val]
  apply le_trans _ (setIntegral_le_integral (s:=Metric.closedBall 0 s) hf
    (Filter.Eventually.of_forall (fun x => by change 0 ≤ F x; unfold F; positivity)))
  have hf1 : IntegrableOn (fun _ : Z n => (1:ℝ)) (Metric.closedBall 0 s) volume :=
    integrableOn_const (measure_closedBall_lt_top.ne)
  have h := setIntegral_mono_on hf1 hf.integrableOn measurableSet_closedBall
    (fun x hx => by
      rw [Metric.mem_closedBall,dist_zero_right] at hx
      change 1 ≤ exp _*exp _
      rw [← exp_add,one_le_exp_iff]
      nlinarith [mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hx 2) hb.le])
  simpa [setIntegral_const] using h

theorem ball (s : ℝ) (hs : 0<s) (n : ℕ) (hn : 0<n) :
    volume.real (Metric.closedBall (0 : Z n) s) ≤
      (√(2*π*exp 1)*(s/√(n:ℝ)))^n := by
  have hp : 0 < (n:ℝ) := by exact_mod_cast hn
  let b := (n:ℝ)/(2*s^2)
  have hb : 0<b := by unfold b; positivity
  refine (gaussMajorant b s hb n).trans_eq ?_
  rw [show b*s^2 = (n:ℝ)*(1/2) by unfold b; field_simp,exp_nat_mul,←mul_pow]
  congr 1
  have h : (exp (1/2)*√(π/b))^2 = (√(2*π*exp 1)*(s/√(n:ℝ)))^2 := by
    rw [mul_pow,mul_pow,div_pow,←exp_nat_mul,Real.sq_sqrt (by positivity),
      Real.sq_sqrt (by positivity),Real.sq_sqrt hp.le]
    norm_num
    unfold b
    field_simp
  exact (sq_eq_sq₀ (by positivity) (by positivity)).mp h


-- Distinct transcripts. A query depends only on the previous replies.
theorem adaptive {ι : Type*} [Fintype ι] (x : ι → E) (a : ι → Fin t → E)
    (c y : ι → Fin t → ℝ) (A R : ℝ) (ht : 0<t) (hA : 0≤A) (hR : 0≤R)
    (ha : ∀ l i, ‖a l i‖ ≤ A) (hx : ∀ l, ‖x l‖ ≤ R)
    (answers : ∀ l i, y l i = ⟪a l i,x l⟫+c l i)
    (tree : ∀ l k i, (∀ j < i, y l j = y k j) →
      a l i=a k i ∧ c l i=c k i ∧ (y l i≠y k i → 1 ≤ |y l i-y k i|))
    (inj : Function.Injective y) :
    (Fintype.card ι : ℝ) ≤ (√(2*π*exp 1)*(A*R/√(t:ℝ)+1/2))^t := by
  classical
  have hf := leafBound x a A R hA ha hx (by
    intro l k hne
    let F := Finset.univ.filter (fun i => y l i ≠ y k i)
    have ne : F.Nonempty := by
      by_contra h
      apply hne
      apply inj
      ext i
      by_contra he
      exact h ⟨i,Finset.mem_filter.mpr ⟨mem_univ _,he⟩⟩
    let i := F.min' ne
    have hist (j) (hj : j < i) : y l j = y k j := by
      by_contra he
      exact (not_le_of_gt hj) (Finset.min'_le F j (mem_filter.mpr ⟨mem_univ _,he⟩))
    have eq (j) (hj : j ≤ i) := tree l k j (fun s hs => hist s (lt_of_lt_of_le hs hj))
    refine ⟨i,fun j hj => (eq j hj).1,?_,?_⟩
    · intro j hj
      have hp := hist j hj
      rw [answers,answers,(eq j hj.le).2.1] at hp
      exact add_right_cancel hp
    · have gap := (eq i le_rfl).2.2 (mem_filter.mp (F.min'_mem ne)).2
      rwa [answers,answers,(eq i le_rfl).2.1,add_sub_add_right_eq_sub] at gap)
  have hr : 0 < A*R+√(t:ℝ)/2 := by positivity
  have hh := ENNReal.toReal_mono measure_closedBall_lt_top.ne hf
  rw [ENNReal.toReal_natCast] at hh
  refine (hh.trans (ball _ hr t ht)).trans_eq ?_
  rw [add_div,div_right_comm (√(t:ℝ)) 2,div_self (by positivity)]

theorem digit (M c : ℤ) : (2*c-M-1)+(M-1)=2*(c-1) := by ring
theorem prune (good bad a b : ℝ) (p : 2/3≤good) (q : bad≤1/4)
    (r : good-a≤1/8) (s : b-bad≤1/8) : b<a := by linarith
end
end Probes121
