import Check119.Blind121
namespace Pilot121

theorem binaryBranch (t v h r : ℕ) (hh : 0<h) (hv : v≤r) (hr : r≤h) :
    (t+v)/h=t/h ∨ (t+v)/h=t/h+1 := by
  have h1 := Nat.div_le_div_right (show t≤t+v by omega) (c:=h)
  have h2 := Nat.div_le_div_right (show t+v≤t+h by omega) (c:=h)
  rw [Nat.add_div_right t hh] at h2
  omega

theorem noMissing (l b k h : ℕ) (hh : 0<h) (eq : l=k*h) (hb : b≤l) :
    (l-b)/h=k ↔ b=0 := by
  constructor
  · intro ht
    have := (Nat.le_div_iff_mul_le hh).mp (le_of_eq ht.symm)
    omega
  intro he
  rw [he,Nat.sub_zero,eq,Nat.mul_div_cancel _ hh]

theorem cleanRef (h v : ℕ) (hh : 0<h) : (h-1+v)/h=0 ↔ v=0 := by
  rw [Nat.div_eq_zero_iff]
  omega

theorem medianMoment (m μ V : ℝ) (near : (m-μ)^2 ≤ 2*V) :
    V+(μ-m)^2 ≤ 3*V := by nlinarith

theorem centers (h b a : ℝ) (hb : 1≤b) (h1 : h≤b)
    (ha : 1≤a) : h+a*b≤2*a*b := by nlinarith

theorem pilotGrid (p t r m u : ℝ)
    (eq : (1-p)*r=(t-m)*(1-u))
    : (1-u)*((1-p)*r)=(t-m)*(1-u)^2 := by rw [eq]; ring

theorem prev (p y t e : ℝ) (h : y≤p*t+e)
    (ht : t>0) (hy : t≤2*y) (he : 6*e≤t) : 1≤3*p := by
  apply le_of_mul_le_mul_right _ ht
  linarith

theorem ratio (p y t e w : ℝ) (hp : 1≤3*p) (h : |t*p-y|≤e)
    (hw : 3*e ≤ w) : |t*p-y| ≤ w*p := by
  have : 0≤e := (abs_nonneg _).trans h
  nlinarith

theorem star (b h M : ℝ) (hb : 100<b) (hh : 2*h≤b+1) (align : 3*M ≤ 4*h) :
    3*b/5 < 2*(b-M) := by linarith

theorem sparse (p h b g : ℝ) (hp : 0≤p) (hg : 0≤g) (scale : h≤2*b*p) :
    p*h*g≤2*b*g*p^2 := by
  nlinarith [mul_le_mul_of_nonneg_left scale (mul_nonneg hp hg)]

theorem upgrade (a t u l : ℝ) (hu : 0≤u)
    (h : a*t≤l) : a*t*u≤l*u := mul_le_mul_of_nonneg_right h hu

end Pilot121
