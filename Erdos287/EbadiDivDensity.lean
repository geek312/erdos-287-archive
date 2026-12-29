import Erdos287.Scheme13Packing
import Erdos287.Scheme9Factor

/-! An exact criterion for splitting the point mass at n across every factorization of a level. -/
namespace Erdos287.EbadiDiv
open Finset Real Scheme13Packing Scheme9
noncomputable section
set_option maxHeartbeats 1300000

variable {n x y : ℕ} {D : ℝ}

/-- Consecutive members in the increasing order of the divisors. -/
def neighbours (n : ℕ) :=
  (n.divisors ×ˢ n.divisors).filter fun z =>
    z.1 < z.2 ∧ ∀ d ∈ n.divisors, d < z.2 → d ≤ z.1

def maxDivisorRatio (n : ℕ) : ℝ :=
  if h : (neighbours n).Nonempty then
    (neighbours n).sup' h (fun z => (z.2:ℝ)/z.1)
  else 1

theorem first_pair (hn : 1 < n) : (1,n.minFac) ∈ neighbours n := by
  have nz : n ≠ 0 := by omega
  refine mem_filter.mpr ⟨mem_product.mpr ⟨Nat.one_mem_divisors.mpr nz,
    Nat.mem_divisors.mpr ⟨Nat.minFac_dvd _,nz⟩⟩,(Nat.minFac_prime hn.ne').one_lt,?_⟩
  intro d hd h
  by_contra! l
  exact h.not_ge (Nat.minFac_le_of_dvd l (Nat.dvd_of_mem_divisors hd))

theorem ratio_le (hn : 1 < n) {c : ℝ} :
    maxDivisorRatio n ≤ c ↔ ∀ z ∈ neighbours n, (z.2:ℝ)/z.1 ≤ c := by
  rw [maxDivisorRatio,dif_pos (show (neighbours n).Nonempty from ⟨_,first_pair hn⟩)]
  exact sup'_le_iff _ _

theorem gap_test (hd : 1 ≤ D) (hn : 1 < n) (f : Fits D n)
    (h : (x,y) ∈ neighbours n) : (n:ℝ)*y ≤ D*x := by
  obtain ⟨u,_,g⟩ := mem_filter.mp h
  obtain ⟨hx,hy⟩ := mem_product.mp u
  have np : 0 < n := by omega
  have xp : 1 ≤ x := Nat.pos_of_dvd_of_pos (Nat.dvd_of_mem_divisors hx) np
  have xl : 1 ≤ (x:ℝ) := by exact_mod_cast xp
  have yu : (y:ℝ) ≤ n := by exact_mod_cast Nat.le_of_dvd np (Nat.dvd_of_mem_divisors hy)
  have nr : 0 < (n:ℝ) := by positivity
  obtain ⟨a,b,ab,al,bl⟩ := f D 1 hd le_rfl (mul_one _)
  have nd : (n:ℝ) ≤ D := by
    rw [← ab,Nat.cast_mul]
    exact (mul_le_of_le_one_right (Nat.cast_nonneg _) bl).trans al
  by_contra! bad
  have gap : D*x/(n:ℝ) < y := (div_lt_iff₀ nr).mpr (by rwa [mul_comm (y:ℝ)])
  obtain ⟨t,tl,tu⟩ := exists_between gap
  have one : 1 ≤ t := le_trans ((one_le_div nr).mpr
    (nd.trans (le_mul_of_one_le_right (by linarith) xl))) tl.le
  have tp := zero_lt_one.trans_le one
  obtain ⟨r,s,rs,rl,sl⟩ := f t (D/t) one ((one_le_div tp).mpr
    (tu.le.trans (yu.trans nd))) (mul_div_cancel₀ _ tp.ne')
  have rx : (r:ℝ) ≤ x := Nat.cast_le.mpr (g r
    (Nat.mem_divisors.mpr ⟨⟨s,rs.symm⟩,np.ne'⟩) (Nat.cast_lt.mp (rl.trans_lt tu)))
  have ub := mul_le_mul rx ((le_div_iff₀ tp).mp sl) (by positivity) (by positivity)
  have low := (div_lt_iff₀ nr).mp tl
  rw [← rs,Nat.cast_mul] at low
  linarith only [ub,low]

theorem fit_of_gaps (hn : 1 < n)
    (g : ∀ z ∈ neighbours n, (n:ℝ)*z.2 ≤ D*z.1) : Fits D n := by
  intro R S hr hs e
  have nz : n ≠ 0 := by omega
  let T := n.divisors.filter (fun a : ℕ => (a:ℝ) ≤ R)
  have one : 1 ∈ T := mem_filter.mpr ⟨Nat.one_mem_divisors.mpr nz,by simpa using hr⟩
  let x := T.max' ⟨1,one⟩
  obtain ⟨hx,xr⟩ := mem_filter.mp (show x ∈ T from max'_mem _ _)
  have pos : 0 < x := Nat.pos_of_dvd_of_pos (Nat.dvd_of_mem_divisors hx) (by omega)
  obtain ⟨b,eq⟩ := Nat.dvd_of_mem_divisors hx
  refine ⟨x,b,eq.symm,xr,?_⟩
  by_cases h : x < n
  · let U := n.divisors.filter (x < ·)
    have mem : n ∈ U := mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨dvd_refl _,nz⟩,h⟩
    let y := U.min' ⟨n,mem⟩
    obtain ⟨hy,xy⟩ := mem_filter.mp (show y ∈ U from min'_mem _ _)
    have pair : (x,y) ∈ neighbours n := by
      refine mem_filter.mpr ⟨mem_product.mpr ⟨hx,hy⟩,xy,?_⟩
      intro d hd dy
      by_contra! u
      exact dy.not_ge (min'_le _ _ (mem_filter.mpr ⟨hd,u⟩))
    have ry : R < (y:ℝ) := by
      by_contra! t
      exact xy.not_ge (le_max' _ _ (mem_filter.mpr ⟨hy,t⟩))
    have z : (n:ℝ)*R ≤ D*x := (mul_le_mul_of_nonneg_left ry.le (by positivity)).trans
      (g _ pair)
    rw [eq,Nat.cast_mul,← e] at z
    apply le_of_mul_le_mul_left _ (show 0 < (x:ℝ)*R from mul_pos (by positivity)
      (zero_lt_one.trans_le hr))
    linarith only [z]
  have ge : n ≤ x := le_of_not_gt h
  have b1 : b ≤ 1 := by
    apply Nat.le_of_mul_le_mul_left _ pos
    rw [Nat.mul_one,← eq]
    exact ge
  exact (show (b:ℝ) ≤ 1 by exact_mod_cast b1).trans hs

theorem divisor_density_iff_fits (hd : 1 ≤ D) (hn : 1 < n) :
    Fits D n ↔ (n:ℝ)*maxDivisorRatio n ≤ D := by
  have p : 0 < (n:ℝ) := by exact_mod_cast (by omega : 0 < n)
  rw [← le_div_iff₀' p,ratio_le hn]
  have rel (z : ℕ × ℕ) (h : z ∈ neighbours n) :
      (z.2:ℝ)/z.1 ≤ D/n ↔ (n:ℝ)*z.2 ≤ D*z.1 := by
    have a := Nat.pos_of_dvd_of_pos (Nat.dvd_of_mem_divisors
      (mem_product.mp (mem_filter.mp h).1).1) (by omega)
    rw [div_le_div_iff₀ (by positivity) p,mul_comm (z.2:ℝ)]
  exact ⟨fun f z h => (rel z h).mpr (gap_test hd hn f h),
    fun f => fit_of_gaps hn fun z h => (rel z h).mp (f z h)⟩

end
end Erdos287.EbadiDiv
