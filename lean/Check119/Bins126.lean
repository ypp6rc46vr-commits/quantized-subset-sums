import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Fintype.Powerset
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
namespace Bins126
open Finset RealInnerProductSpace
noncomputable section
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

def shift (p y : ℝ) := if p < y then y-p else if y+1 < p then y+1-p else 0

def move (w a : E) (c : ℝ) (y : ℤ) :=
  w + (shift (⟪w,a⟫+c) y / ‖a‖^2) • a

theorem direction (p y u : ℝ) (h : y ≤ u) (g : u ≤ y+1) :
    shift p y ^ 2 ≤ shift p y * (u-p) := by
  unfold shift
  split
  · rename_i hp
    nlinarith only [mul_le_mul_of_nonneg_left h (sub_nonneg.mpr hp.le)]
  split
  · rename_i hp
    nlinarith only [mul_le_mul_of_nonpos_left g (sub_nonpos.mpr hp.le)]
  simp

theorem step (x w a : E) (c A : ℝ) (y : ℤ)
    (h : y ≤ ⟪x,a⟫+c) (g : ⟪x,a⟫+c ≤ y+1) (pa : ‖a‖ ≤ A) :
    shift (⟪w,a⟫+c) y ^ 2 + A^2 * ‖x-move w a c y‖^2 ≤ A^2 * ‖x-w‖^2 := by
  have z := direction (⟪w,a⟫+c) y _ h g
  let e := shift (⟪w,a⟫+c) y
  by_cases ha : a=0
  · subst a
    simp only [inner_zero_right,zero_add,sub_self,mul_zero] at z
    simpa [move] using z
  have aa := pow_pos (norm_pos_iff.mpr ha) 2
  have u : e^2 ≤ e*⟪x-w,a⟫ := by
    rw [inner_sub_left]
    simpa only [e,add_sub_add_right_eq_sub] using z
  have b : ‖a‖^2 * ‖x-move w a c y‖^2 + e^2 ≤ ‖a‖^2 * ‖x-w‖^2 := by
    change ‖a‖^2 * ‖x-(w+(e/‖a‖^2) • a)‖^2 + e^2 ≤ _
    rw [← sub_sub,norm_sub_sq_real,norm_smul,mul_pow,Real.norm_eq_abs,sq_abs,real_inner_smul_right]
    field_simp
    nlinarith [mul_le_mul_of_nonneg_left u aa.le]
  have dec : ‖x-move w a c y‖^2 ≤ ‖x-w‖^2 := by
    apply le_of_mul_le_mul_left _ aa
    nlinarith [sq_nonneg e]
  have big := pow_le_pow_left₀ (norm_nonneg a) pa 2
  change e^2 + _ ≤ _
  nlinarith only [b, mul_nonneg (sub_nonneg.mpr big) (sub_nonneg.mpr dec)]

def state (a : ℕ → E) (c : ℕ → ℝ) (y : ℕ → ℤ) : ℕ → E
  | 0 => 0
  | n+1 => move (state a c y n) (a n) (c n) (y n)

def pred (a : ℕ → E) (c : ℕ → ℝ) (y : ℕ → ℤ) (n : ℕ) :=
  ⟪state a c y n,a n⟫+c n

theorem budget (x : E) (a : ℕ → E) (c : ℕ → ℝ) (y : ℕ → ℤ)
    (A R : ℝ) (hx : ‖x‖ ≤ R) (t : ℕ)
    (ok : ∀ i < t, ‖a i‖ ≤ A ∧ (y i : ℝ) ≤ ⟪x,a i⟫+c i ∧ ⟪x,a i⟫+c i < y i+1) :
    ∑ i ∈ range t, shift (pred a c y i) (y i) ^ 2 ≤ A^2 * R^2 := by
  have e (n : ℕ) (hn : n ≤ t) :
      (∑ i ∈ range n, shift (pred a c y i) (y i) ^ 2) + A^2 * ‖x-state a c y n‖^2 ≤ A^2 * R^2 := by
    induction n with
    | zero =>
      simpa [state] using mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg x) hx 2) (sq_nonneg A)
    | succ n ih =>
      obtain ⟨pa,h,g⟩ := ok n hn
      have b := step x (state a c y n) _ _ A _ h g.le pa
      rw [sum_range_succ,state]
      change _ + shift (pred a c y n) (y n) ^ 2 + _ ≤ _
      unfold pred at *
      linarith only [ih (by omega), b]
  nlinarith only [e t le_rfl,mul_nonneg (sq_nonneg A) (sq_nonneg ‖x-state a c y t‖)]

-- Closest integer, with ties downwards.
def anchor (p : ℝ) := ⌈p-1/2⌉
def side (p : ℝ) (y : ℤ) := decide (anchor p ≤ y)
def gap (p : ℝ) (y : ℤ) : ℕ :=
  if anchor p ≤ y then (y-anchor p).toNat else (anchor p-1-y).toNat

theorem decode (p : ℝ) (y z : ℤ) (e : side p y = side p z)
    (g : gap p y = gap p z) : y = z := by
  unfold side at e
  unfold gap at g
  simp only [decide_eq_decide] at e
  split_ifs at g <;> omega

theorem distance (p : ℝ) (y : ℤ) : (gap p y:ℝ) ≤ 4 * shift p y ^ 2 := by
  have l : (anchor p:ℝ) < p + 1/2 := by unfold anchor; linarith [Int.ceil_lt_add_one (p-1/2)]
  have h : p - 1/2 ≤ (anchor p:ℝ) := Int.le_ceil _
  by_cases z : gap p y = 0
  · rw [z];simp;positivity
  have one : (1:ℝ) ≤ gap p y := by exact_mod_cast (by omega : 1 ≤ gap p y)
  have sep : (gap p y:ℝ)/2 ≤ shift p y ∨ (gap p y:ℝ)/2 ≤ -shift p y := by
    by_cases e : anchor p ≤ y
    · have v : (gap p y:ℤ) = y-anchor p := by unfold gap; rw [if_pos e]; omega
      have u := congrArg (fun z : ℤ => (z : ℝ)) v
      push_cast at u
      left
      rw [shift,if_pos (show p < (y:ℝ) by linarith)]
      linarith
    · have v : (gap p y:ℤ) = anchor p-1-y := by unfold gap; rw [if_neg e]; omega
      have u := congrArg (fun z : ℤ => (z : ℝ)) v
      push_cast at u
      right
      rw [shift,if_neg (show ¬p < (y:ℝ) by linarith),if_pos (show (y:ℝ)+1 < p by linarith)]
      linarith
  rcases sep with a|a
  · nlinarith [pow_le_pow_left₀ (by linarith : 0 ≤ (gap p y:ℝ)/2) a 2]
  · nlinarith [pow_le_pow_left₀ (by linarith : 0 ≤ (gap p y:ℝ)/2) a 2]

def mark (f : ℕ → ℕ) (i : ℕ) := i + ∑ j ∈ range (i+1), f j

theorem monoMark (f : ℕ → ℕ) : StrictMono (mark f) := by
  intro i j ij
  exact Nat.add_lt_add_of_lt_of_le ij
    (sum_le_sum_of_subset (range_mono (Nat.succ_le_succ ij.le)))

theorem codeLimit (f : ℕ → ℕ) (t k : ℕ) (b : ∑ i ∈ range t, f i ≤ k) :
    (range t).image (mark f) ∈ powersetCard t (range (t+k)) := by
  refine mem_powersetCard.mpr ⟨?_,by rw [card_image_of_injective _ (monoMark f).injective,card_range]⟩
  intro m hm
  obtain ⟨i,hi,rfl⟩ := mem_image.mp hm
  have it := mem_range.mp hi
  exact mem_range.mpr (Nat.add_lt_add_of_lt_of_le it
    ((sum_le_sum_of_subset (range_mono (show i+1 ≤ t from it))).trans b))

theorem sameMark (f g : ℕ → ℕ) (t i : ℕ) (it : i<t)
    (im : (range t).image (mark f) = (range t).image (mark g))
    (same : ∀ j < i, f j = g j) : f i = g i := by
  have eq (j : ℕ) (hj : j < i) : mark f j = mark g j :=
    congrArg (j+·) (sum_congr rfl fun l hl => same l (lt_of_lt_of_le
      (mem_range.mp hl) (show j+1 ≤ i from hj)))
  have one (u v : ℕ → ℕ) (em : (range t).image (mark u) = (range t).image (mark v))
      (pr : ∀ j < i, mark u j = mark v j) : mark v i ≤ mark u i := by
    have mi : mark u i ∈ (range t).image (mark v) := em ▸ mem_image_of_mem _ (mem_range.mpr it)
    obtain ⟨j,_,h⟩ := mem_image.mp mi
    rw [← h]
    apply (monoMark v).monotone
    by_contra! hji
    rw [← pr j hji] at h
    exact ((monoMark u) hji).ne h
  have ee := le_antisymm (one g f im.symm fun j hj => (eq j hj).symm) (one f g im eq)
  unfold mark at ee
  simp only [sum_range_succ] at ee
  rw [sum_congr (rfl : range i = range i)
    (show ∀ j ∈ range i, f j = g j from fun j hj => same j (mem_range.mp hj))] at ee
  exact Nat.add_left_cancel (Nat.add_left_cancel ee)
theorem history (a b : ℕ → E) (c d : ℕ → ℝ) (y z : ℕ → ℤ)
    (n : ℕ) (past : ∀ i < n, a i = b i ∧ c i = d i ∧ y i = z i) :
    state a c y n = state b d z n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    obtain ⟨u,v,w⟩ := past n (by omega)
    rw [state,state,ih (fun i h => past i (by omega)),u,v,w]

-- One reachable witness per padded leaf. Vectors and offsets are already
-- divided by that node's own bin width, so A is the normalized bound.
theorem coarse {ι : Type*} [Fintype ι] (t : ℕ) (A R : ℝ)
    (x : ι → E) (a : ι → ℕ → E) (c : ι → ℕ → ℝ) (y : ι → ℕ → ℤ)
    (hx : ∀ l, ‖x l‖ ≤ R)
    (ok : ∀ l i, i<t → ‖a l i‖ ≤ A ∧ (y l i:ℝ) ≤ ⟪x l,a l i⟫+c l i ∧
      ⟪x l,a l i⟫+c l i < y l i + 1)
    (split : ∀ l m, l ≠ m → ∃ i < t, y l i ≠ y m i ∧
      (∀ j ≤ i, a l j = a m j ∧ c l j = c m j) ∧ (∀ j < i, y l j = y m j)) :
    Fintype.card ι ≤ 2^t * (t+⌊4*(A^2*R^2)⌋₊).choose t := by
  classical
  let k := ⌊4*(A^2*R^2)⌋₊
  let p := fun l => pred (a l) (c l) (y l)
  let f := fun l i => gap (p l i) (y l i)
  have total (l) : ∑ i ∈ range t, f l i ≤ k := by
    apply Nat.le_floor
    rw [Nat.cast_sum]
    refine (sum_le_sum fun i _ => distance (p l i) (y l i)).trans ?_
    rw [← mul_sum]
    exact mul_le_mul_of_nonneg_left (budget (x l) (a l) (c l) (y l) A R (hx l) t (ok l)) (by norm_num)
  let P := powersetCard t (range (t+k))
  let code : ι → (Fin t → Bool) × ↥P := fun l =>
    ⟨fun i => side (p l i) (y l i),⟨_,codeLimit (f l) t k (total l)⟩⟩
  have inj : Function.Injective code := by
    intro l m eq
    by_contra ne
    obtain ⟨i,it,diff,same,old⟩ := split l m ne
    have pr (j) (hj : j ≤ i) : p l j = p m j := by
      have st := history (a l) (a m) (c l) (c m) (y l) (y m) j
        (fun r hr => ⟨(same r (by omega)).1,(same r (by omega)).2,old r (by omega)⟩)
      dsimp only [p,pred]
      rw [st,(same j hj).1,(same j hj).2]
    have sign : side (p l i) (y l i) = side (p m i) (y m i) :=
      congrFun (congrArg Prod.fst eq) ⟨i,it⟩
    have gm : gap (p l i) (y l i) = gap (p m i) (y m i) :=
      sameMark (f l) (f m) t i it (congrArg Subtype.val (congrArg Prod.snd eq))
        (fun j hj => by dsimp only [f];rw [pr j hj.le,old j hj])
    rw [pr i le_rfl] at sign gm
    exact diff (decode _ _ _ sign gm)
  have u := Fintype.card_le_of_injective code inj
  simpa [Fintype.card_prod,Fintype.card_fun,P,card_powersetCard,k] using u

-- The original features and variable positive bin widths.
theorem transcript {ι : Type*} [Fintype ι] (t : ℕ) (A R h : ℝ) (ph : 0 < h)
    (x : ι → E) (a : ι → ℕ → E) (b c : ι → ℕ → ℝ)
    (hx : ∀ l, ‖x l‖ ≤ R)
    (ok : ∀ l i, i<t → ‖a l i‖ ≤ A ∧ h ≤ b l i)
    (split : ∀ l m, l ≠ m → ∃ i < t,
      ⌊(⟪a l i,x l⟫+c l i)/b l i⌋ ≠ ⌊(⟪a m i,x m⟫+c m i)/b m i⌋ ∧
      (∀ j ≤ i, a l j = a m j ∧ b l j = b m j ∧ c l j = c m j) ∧
      (∀ j < i, ⌊(⟪a l j,x l⟫+c l j)/b l j⌋ = ⌊(⟪a m j,x m⟫+c m j)/b m j⌋)) :
    Fintype.card ι ≤ 2^t * (t+⌊4*(A^2*R^2/h^2)⌋₊).choose t := by
  rw [show A^2*R^2/h^2=(A/h)^2*R^2 by ring]
  apply coarse t (A/h) R x (fun l i => (b l i)⁻¹ • a l i) (fun l i => c l i/b l i)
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
end Bins126
