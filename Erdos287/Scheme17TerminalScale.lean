import Erdos287.Scheme16PinReserve

/-! The first strict power above M^(13/25). Integer division costs one in the lower bound. -/
namespace Erdos287.Scheme17Terminal
open Finset Real Filter Scheme14 Scheme14Digit Scheme15Completion Scheme15Row
open scoped Classical
noncomputable section
set_option maxHeartbeats 1500000


structure Scale (M d N : ℕ) : Prop where
  first : ∃ k : ℕ, d=6^(k+1) ∧ ((6^k:ℕ):ℝ) ≤ (M:ℝ)^((13:ℝ)/25)
  above : (M:ℝ)^((13:ℝ)/25) < d
  eq : M/d = N
  upper : (N:ℝ) ≤ (M:ℝ)^((12:ℝ)/25)
  lower : (M:ℝ)^((12:ℝ)/25) < 6*((N:ℝ)+1)
  smooth : M ≤ N^3
  low : Nat.sqrt M < d
  pos : 0<N
  even : Even d
  grid : d*Nat.lcmUpto (cut N) ∣ Nat.lcmUpto (Nat.sqrt M)
  avoid : ∀ t p b j : ℕ, p.Prime → t = p^(b+1) → j ∣ Nat.lcmUpto (cut N) → ¬d ∣ t*j

theorem on_scales {P : ℕ → Prop} (h : ∀ᶠ n : ℕ in atTop, P n) :
    ∀ᶠ M : ℕ in atTop, ∀ d N, Scale M d N → P N := by
  obtain ⟨n,h⟩ := eventually_atTop.mp h
  filter_upwards [eventually_ge_atTop (n^3)] with M big d N sc
  exact h N ((Nat.pow_le_pow_iff_left (show 3≠0 by decide)).mp (big.trans sc.smooth))

private theorem grid_size {M d N k : ℕ} (d₀ : d=6^(k+1)) (mp : 0 < M)
    (du : (d:ℝ) ≤ (M:ℝ)^((3:ℝ)/5)) (nm : N ≤ M) :
    3^(k+1)*cut N ≤ Nat.sqrt M := by
  have v : ((3^(k+1):ℕ):ℝ)^3 ≤ (d:ℝ)^2 := by
    exact_mod_cast (show (3^(k+1):ℕ)^3 ≤ d^2 by
      rw [d₀,←pow_mul,←pow_mul,mul_comm (k+1),mul_comm (k+1),pow_mul,pow_mul]
      exact Nat.pow_le_pow_left (by decide) _)
  have a : ((3^(k+1):ℕ):ℝ) ≤ (M:ℝ)^((2:ℝ)/5) := by
    apply (pow_le_pow_iff_left₀ (by positivity) (by positivity) (show 3≠0 by decide)).mp
    refine (v.trans (pow_le_pow_left₀ (by positivity) du 2)).trans_eq ?_
    rw [←rpow_mul_natCast (by positivity),←rpow_mul_natCast (by positivity)]
    norm_num
  have b : (cut N:ℝ) ≤ (M:ℝ)^((1:ℝ)/10) :=
    (Nat.floor_le (by positivity)).trans
      (rpow_le_rpow (by positivity) (Nat.cast_le.mpr nm) (by norm_num))
  apply Nat.le_sqrt'.mpr
  have e : ((((3^(k+1):ℕ):ℝ)*(cut N:ℝ)))^2 ≤ M := by
    refine (pow_le_pow_left₀ (by positivity) (mul_le_mul a b (by positivity) (by positivity)) 2).trans_eq ?_
    rw [←rpow_add (by positivity),←rpow_mul_natCast (by positivity)]
    norm_num
  exact_mod_cast e

theorem scales : ∀ᶠ M : ℕ in atTop, ∃ d N : ℕ, Scale M d N := by
  have xp := tendsto_natCast_atTop_atTop (R:=ℝ)
  filter_upwards [eventually_ge_atTop 2,
    ((tendsto_rpow_atTop (by norm_num : (0:ℝ)<2/25)).comp xp).eventually_ge_atTop 6,
    ((tendsto_rpow_atTop (by norm_num : (0:ℝ)<11/75)).comp xp).eventually_ge_atTop 12]
    with M m a b
  have ml : 1 ≤ (M:ℝ) := by exact_mod_cast (show 1≤M by omega)
  have mp := zero_lt_one.trans_le ml
  change 6 ≤ (M:ℝ)^((2:ℝ)/25) at a
  change 12 ≤ (M:ℝ)^((11:ℝ)/75) at b
  let X := (M:ℝ)^((13:ℝ)/25)
  let Y := (M:ℝ)^((12:ℝ)/25)
  have Xp : 0<X := by unfold X; positivity
  have Yp : 0<Y := by unfold Y; positivity
  have xy : X*Y = M := by unfold X Y;rw [←rpow_add mp];norm_num
  let k := Nat.log 6 ⌊X⌋₊
  let d := 6^(k+1)
  let N := M/d
  have sp : 0<⌊X⌋₊ := Nat.floor_pos.mpr (one_le_rpow ml (by norm_num))
  have dl : X < d := by
    exact lt_of_not_ge fun c => (Nat.not_le_of_gt
      (Nat.lt_pow_succ_log_self (by decide : 1<6) ⌊X⌋₊)) (Nat.le_floor c)
  have high : ((6^k:ℕ):ℝ) ≤ X :=
    (Nat.cast_le.mpr (Nat.pow_log_le_self _ sp.ne')).trans (Nat.floor_le Xp.le)
  have du : (d:ℝ) ≤ 6*X := by
    unfold d; rw [pow_succ',Nat.cast_mul,Nat.cast_ofNat]
    exact mul_le_mul_of_nonneg_left high (by norm_num)
  have cap : (d:ℝ) ≤ (M:ℝ)^((3:ℝ)/5) := by
    refine (du.trans (mul_le_mul_of_nonneg_right a Xp.le)).trans_eq ?_
    unfold X; rw [←rpow_add mp];norm_num
  have dp : 0<d := Nat.cast_pos.mp (Xp.trans dl)
  have lo : Nat.sqrt M < d := by
    have z : (Nat.sqrt M:ℝ) ≤ √(M:ℝ) := (Real.le_sqrt (by positivity) (by positivity)).mpr
      (by exact_mod_cast Nat.le_sqrt'.mp (le_refl (Nat.sqrt M)))
    rw [sqrt_eq_rpow] at z
    exact Nat.cast_lt.mp ((z.trans (rpow_le_rpow_of_exponent_le ml (by norm_num))).trans_lt dl)
  have u : (N:ℝ) ≤ Y := by
    apply le_of_mul_le_mul_left _ Xp
    rw [xy]
    exact (mul_le_mul_of_nonneg_right dl.le (Nat.cast_nonneg _)).trans
      (by exact_mod_cast Nat.mul_div_le M d)
  have l : Y < 6*((N:ℝ)+1) := by
    have t : (M:ℝ) < ((N:ℝ)+1)*d := by
      exact_mod_cast (show M < (N+1)*d from (Nat.div_lt_iff_lt_mul dp).mp (lt_add_one N))
    have y := t.trans_le (mul_le_mul_of_nonneg_left du (by positivity))
    apply lt_of_mul_lt_mul_left _ Xp.le
    rw [xy]
    linarith only [y]
  have smooth : M ≤ N^3 := by
    let Z := (M:ℝ)^((1:ℝ)/3)
    have z : 12*Z ≤ Y := by
      refine (mul_le_mul_of_nonneg_right b (by unfold Z;positivity)).trans_eq ?_
      unfold Z Y; rw [←rpow_add mp]; norm_num
    have zn : Z ≤ N := by linarith [show 1≤Z from one_le_rpow ml (by norm_num)]
    have fit := pow_le_pow_left₀ (show 0≤Z by unfold Z;positivity) zn 3
    unfold Z at fit
    rw [←rpow_mul_natCast mp.le,show (1:ℝ)/3*↑(3:ℕ)=1 by norm_num,rpow_one] at fit
    exact_mod_cast fit
  have np : 0<N := by by_contra! h; rw [Nat.eq_zero_of_le_zero h] at smooth;norm_num at smooth;omega
  have cp : 0<cut N := Nat.floor_pos.mpr
    (one_le_rpow (by exact_mod_cast np) (by norm_num))
  have ct : cut N^10 ≤ N := by
    have v : (cut N:ℝ)^10 ≤ N := by
      refine (pow_le_pow_left₀ (by positivity)
        (show (cut N:ℝ) ≤ (N:ℝ)^((1:ℝ)/10) from Nat.floor_le (by positivity)) 10).trans ?_
      rw [←rpow_mul_natCast (by positivity)];norm_num
    exact_mod_cast v
  have lt : cut N < 2^(k+1) := by
    have nd : N < d := Nat.cast_lt.mp (u.trans_lt
      ((rpow_le_rpow_of_exponent_le ml (by norm_num)).trans_lt dl))
    apply (Nat.pow_lt_pow_iff_left (show 10≠0 by decide)).mp
    refine (ct.trans_lt nd).trans_le ?_
    rw [←pow_mul,mul_comm,pow_mul]
    exact Nat.pow_le_pow_left (by decide) _
  have dv : d ∣ Nat.lcmUpto (3^(k+1)) := by
    change (2*3)^(k+1) ∣ _
    rw [mul_pow]
    exact (((by decide : Nat.Coprime 2 3).pow_left _).pow_right _).mul_dvd_of_dvd_of_dvd
      (member_lcm (show 0 < _ by positivity) (Nat.pow_le_pow_left (by decide) _))
      (member_lcm (show 0 < _ by positivity) le_rfl)
  refine ⟨d,N,⟨k,rfl,high⟩,dl,rfl,u,l,smooth,lo,np,?_,?_,?_⟩
  · exact even_iff_two_dvd.mpr ((by decide : 2 ∣ 6).trans (dvd_pow_self _ (by omega)))
  · exact (Nat.mul_dvd_mul dv (dvd_refl _)).trans
      ((Scheme16Pin.lcm_product (by positivity) cp).trans
        (mono_lcm (grid_size rfl (by omega) cap (Nat.div_le_self _ _))))
  · intro t p b j
    exact Scheme16Pin.no_overlap lt

end
end Erdos287.Scheme17Terminal

