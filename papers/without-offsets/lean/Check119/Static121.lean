import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
namespace Static121

theorem loss (b p s : ℝ) (hp : p≤1/2) (hb : 0≤b) :
    b/2 - |s-b*p| ≤ b-s := by
  linarith [le_abs_self (s-b*p),mul_le_mul_of_nonneg_left hp hb]

theorem covers (b h a : ℕ) (hb : 2*h ≤ b+1) (ha : b≤2*a) :
    h≤a := by omega

def bit (u a : ℕ) : ℝ := if a≤u then 1 else 0

theorem influence (u a : ℕ) (p : ℝ) (h : 0<a) :
    p/2*bit (u+1) a - p/2*bit u a =
    p/2*(if u=a-1 then (1:ℝ) else 0) := by
  unfold bit
  split_ifs <;> first | omega | ring

theorem centered (b a l x z d j : ℝ) (eq : x=a-1) (err : d=(z-l)-(x-(b-j))) :
    z-l-(a-b) = d+j-1 := by linarith

theorem margin (p a x z : ℝ) (hp : 1/4≤p) (ha : 0≤a)
    (good : p/2*a≤x) (wrong : z≤0) : a/8≤|x-z| := by
  nlinarith [le_abs_self (x-z)]

theorem filterBound (L y j r : ℝ) (big : 2≤L*r) (hj : 0≤j ∧ j≤1)
    (bad : L*r < |y+j-1|) : L*r/2 < |y| := by
  rcases lt_or_ge y 0 with h|h
  · rw [abs_of_neg h];rw [abs_of_nonpos (show y+j-1≤0 by linarith)] at bad
    linarith
  rw [abs_of_nonneg h]
  rcases lt_abs.mp bad with hh|hh <;> linarith

theorem geometric (a b : ℝ) (ha : 0≤a) (hb : b≤1/256) :
    8*a*b≤a/32 := by nlinarith [mul_le_mul_of_nonneg_left hb ha]

theorem conditional (a b : ℝ) (ha : a≤1/8) (hb : 63/64≤b) : a<b/4 := by linarith

theorem before (k h d : ℕ) (hk : k+1=h) (hd : d≤1) :
    h≤k+d ↔ d=1 := by omega
end Static121
