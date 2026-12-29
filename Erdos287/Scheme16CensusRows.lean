import Erdos287.Scheme16CensusPrime

/-! Counting multiples in a moving interval. Above the square root, every row is disjoint from every other prime row. -/
namespace Erdos287.Scheme16Census
open Filter Finset Real Scheme15Band
noncomputable section
set_option maxHeartbeats 1200000

def multiples (a b r : ℕ) := (Icc a b).filter fun n => r ∣ n

def rows (M a b r : ℕ) (Y : ℝ) :=
  (P M Y).biUnion fun p => multiples a b (r*p)

variable {a b n M r : ℕ} {Y : ℝ}

theorem rounding (rp : 0<r) (n : ℕ) :
    ((n/r:ℕ):ℝ) ≤ (n:ℝ)/r ∧ (n:ℝ)/r < ((n/r:ℕ):ℝ)+1 := by
  have p : (0:ℝ) < r := by exact_mod_cast rp
  rw [le_div_iff₀ p,div_lt_iff₀ p,mul_comm _ (r:ℝ)] -- first product
  constructor
  · exact_mod_cast Nat.mul_div_le n r
  · rw [mul_comm]
    exact_mod_cast Nat.lt_mul_div_succ n rp

theorem endpoints (ha : 1≤a) (ab : a≤b) (rp : 0<r) :
    |((multiples a b r).card:ℝ) - ((b:ℝ)-a)/r| ≤ 2 := by
  let D := fun n => (Ioc 0 n).filter fun i => r ∣ i
  have eq : multiples a b r = D b \ D (a-1) := by
    ext x
    constructor
    · intro h
      obtain ⟨t,dv⟩ := mem_filter.mp h
      obtain ⟨u,v⟩ := mem_Icc.mp t
      refine Finset.mem_sdiff.mpr ⟨mem_filter.mpr ⟨mem_Ioc.mpr ⟨by omega,v⟩,dv⟩,?_⟩
      intro bad
      have z := (mem_Ioc.mp (mem_filter.mp bad).1).2
      omega
    · intro h
      obtain ⟨k,bd⟩ := Finset.mem_sdiff.mp h
      obtain ⟨bnd,dv⟩ := mem_filter.mp k
      obtain ⟨u,v⟩ := mem_Ioc.mp bnd
      refine mem_filter.mpr ⟨mem_Icc.mpr ⟨?_,v⟩,dv⟩
      by_contra! lt
      exact bd (mem_filter.mpr ⟨mem_Ioc.mpr ⟨u,by omega⟩,dv⟩)
  have sub : D (a-1) ⊆ D b :=
    filter_subset_filter _ (Ioc_subset_Ioc_right (by omega))
  have h : ((multiples a b r).card:ℝ) =
      ((b/r:ℕ):ℝ) - (((a-1)/r:ℕ):ℝ) := by
    rw [eq,card_sdiff_of_subset sub,Nat.cast_sub (card_le_card sub)]
    simp only [D,Nat.Ioc_filter_dvd_card_eq_div]
  have w := rounding rp (a-1)
  rw [Nat.cast_sub ha, Nat.cast_one, sub_div] at w
  have t : (1:ℝ)/r ≤ 1 := (div_le_one (Nat.cast_pos.mpr rp)).mpr (by exact_mod_cast rp)
  rw [h,sub_div,abs_le]
  constructor <;> linarith only [w,rounding rp b,t,show (0:ℝ) ≤ 1/r by positivity]

theorem rows_count (ha : 1≤a) (ab : a≤b) (bm : b≤M) (rp : 0<r)
    (y : √(M:ℝ) ≤ Y) :
    |((rows M a b r Y).card:ℝ) - ((b:ℝ)-a)/r * weight M Y| ≤ 2*(P M Y).card := by
  have ypos := (sqrt_nonneg _).trans y
  have dis : (P M Y : Set ℕ).PairwiseDisjoint (fun p => multiples a b (r*p)) := by
    intro p hp q hq ne
    obtain ⟨pp,lp,_⟩ := (P_iff ypos).mp hp
    obtain ⟨pq,lq,_⟩ := (P_iff ypos).mp hq
    refine disjoint_left.mpr ?_
    intro i hi hj
    obtain ⟨bnd,di⟩ := mem_filter.mp hi
    have hiq := (mem_filter.mp hj).2
    have cop := (Nat.coprime_primes pp pq).mpr ne
    have dv := cop.mul_dvd_of_dvd_of_dvd
      ((dvd_mul_left _ r).trans di) ((dvd_mul_left _ r).trans hiq)
    have le := (Nat.le_of_dvd (ha.trans (mem_Icc.mp bnd).1) dv).trans
      ((mem_Icc.mp bnd).2.trans bm)
    have hi' := mul_lt_mul_of_le_of_lt_of_nonneg_of_pos
      (y.trans lp.le) (y.trans_lt lq) (sqrt_nonneg _) (ypos.trans_lt lp)
    rw [Real.mul_self_sqrt (Nat.cast_nonneg M)] at hi'
    exact hi'.not_ge (by exact_mod_cast le)
  rw [rows,card_biUnion dis,Nat.cast_sum,weight,mul_sum,← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  rw [mul_comm 2,← nsmul_eq_mul,← sum_const]
  apply sum_le_sum
  intro p h
  have pp := ((P_iff ypos).mp h).1.pos
  have t := endpoints ha ab (Nat.mul_pos rp pp)
  rw [Nat.cast_mul] at t
  simpa [div_eq_mul_inv,mul_assoc,mul_comm,mul_left_comm] using t

end
end Erdos287.Scheme16Census
