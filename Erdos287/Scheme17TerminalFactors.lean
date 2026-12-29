import Erdos287.Scheme16PinReserve

/-! All four resampling factors have the same prescribed fourth-root range. -/
namespace Erdos287.Scheme17Terminal
open Finset Real Filter Scheme14 Scheme14Digit Scheme15Completion Scheme15Row
open scoped Classical
noncomputable section
set_option maxHeartbeats 1500000


open Scheme15Pool

def alpha := ((7002:ℝ)/10000)^((1:ℝ)/4)
def beta := ((7008:ℝ)/10000)^((1:ℝ)/4)

theorem endpoints : 9/10 < alpha ∧ alpha < beta ∧ beta < 1 ∧
    alpha^4 = (7002:ℝ)/10000 ∧ beta^4 = (7008:ℝ)/10000 := by
  have l : alpha^4 = (7002:ℝ)/10000 := by
    unfold alpha; rw [←rpow_mul_natCast (by norm_num)];norm_num
  have r : beta^4 = (7008:ℝ)/10000 := by
    unfold beta; rw [←rpow_mul_natCast (by norm_num)];norm_num
  have lp : 0 ≤ alpha := by unfold alpha;positivity
  have rp : 0 ≤ beta := by unfold beta;positivity
  refine ⟨?_,?_,?_,l,r⟩
  · apply (pow_lt_pow_iff_left₀ (by norm_num) lp (show 4≠0 by decide)).mp
    rw [l];norm_num
  · apply (pow_lt_pow_iff_left₀ lp rp (show 4≠0 by decide)).mp
    rw [l,r];norm_num
  · apply (pow_lt_pow_iff_left₀ rp (by norm_num) (show 4≠0 by decide)).mp
    rw [r];norm_num

def Band (M n : ℕ) := 7002*M < 10000*n ∧ 10000*n < 7008*M

def Narrow (M q : ℕ) (c : ℝ) (A B : Finset ℕ) : Prop :=
  SupplyBox M q c A B ∧ ∀ z ∈ box A B, Band M (prod4 z q)

private theorem wide {X : ℝ} {n : ℕ} (h : alpha*X<n ∧ (n:ℝ)<beta*X) (xp : 0<X) :
    9/10*X<n ∧ (n:ℝ)<X :=
  ⟨(mul_lt_mul_of_pos_right endpoints.1 xp).trans h.1,
    h.2.trans (mul_lt_of_lt_one_left xp endpoints.2.2.1)⟩

theorem assemble {M q : ℕ} {A B : Finset ℕ} {X c : ℝ}
    (hc : 0 < c) (qp : 0 < q) (hp : 0 < X) (xe : X=(M:ℝ)^((1:ℝ)/4))
    (a : c*(X/q) ≤ A.card) (b : c*X ≤ B.card)
    (ha : ∀ x ∈ A, alpha*(X/q) < x ∧ (x:ℝ)<beta*(X/q) ∧ Even (q*x))
    (hb : ∀ x ∈ B, alpha*X < x ∧ (x:ℝ)<beta*X)
    (hd : ∀ u ∈ A, ∀ v ∈ B, ∀ w ∈ B, ∀ t ∈ B,
      q*u*v*w*t ∣ Nat.lcmUpto ⌊(M:ℝ)^((1:ℝ)/10)⌋₊) :
    Narrow M q (min c (c^4)) A B := by
  refine ⟨box_assemble hc qp hp xe a b ?_ (fun x h => wide (hb _ h) hp) hd,?_⟩
  · intro j hj
    obtain ⟨l,r,e⟩ := ha j hj
    obtain ⟨i,o⟩ := wide ⟨l,r⟩ (by positivity)
    exact ⟨i,o,e⟩
  rintro ⟨u,v,w,t⟩ h
  unfold Scheme15Pool.box at h
  simp only [mem_product] at h
  obtain ⟨i,j,k,m⟩ := h
  have qpos : 0<(q:ℝ) := by positivity
  have e : X^4=(M:ℝ) := xe.symm ▸ four_quarters M
  have ap : 0<alpha := by unfold alpha;positivity
  have bp := ap.trans endpoints.2.1
  obtain ⟨ul,ur,_⟩ := ha u i
  obtain ⟨vl,vr⟩ := hb v j
  obtain ⟨wl,wr⟩ := hb w k
  obtain ⟨tl,tr⟩ := hb t m
  rw [←mul_div_assoc,div_lt_iff₀ qpos,mul_comm (u:ℝ)] at ul
  rw [←mul_div_assoc,lt_div_iff₀ qpos,mul_comm (u:ℝ)] at ur
  have lo : (alpha*X)^4 < (q:ℝ)*u*v*w*t := by
    rw [show (alpha*X)^4=alpha*X*(alpha*X)*(alpha*X)*(alpha*X) by ring]
    gcongr
  have hi : (q:ℝ)*u*v*w*t < (beta*X)^4 := by
    rw [show (beta*X)^4=beta*X*(beta*X)*(beta*X)*(beta*X) by ring]
    exact mul_lt_mul_of_le_of_lt_of_nonneg_of_pos
      (mul_le_mul (mul_le_mul ur.le vr.le (by positivity) (by positivity)) wr.le
        (by positivity) (by positivity)) tr (by positivity) (by positivity)
  rw [mul_pow,endpoints.2.2.2.1,e] at lo
  rw [mul_pow,endpoints.2.2.2.2,e] at hi
  change 7002*M < 10000*(q*u*v*w*t) ∧ 10000*(q*u*v*w*t) < 7008*M
  exact_mod_cast (show 7002*(M:ℝ) < 10000*((q:ℝ)*u*v*w*t) ∧
    10000*((q:ℝ)*u*v*w*t) < 7008*(M:ℝ) by constructor <;> linarith)

end
end Erdos287.Scheme17Terminal

