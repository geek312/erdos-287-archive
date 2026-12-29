import Erdos287.Scheme13EntropyTheta

/-! Count potential omissions for moving bands. The list of possible
exceptions will be subtracted once from their union. -/
namespace Erdos287.Scheme13MovingBands
open Finset Filter Real Scheme13EntropyTheta
open private band band_mem from Erdos287.Scheme12Bands
noncomputable section

variable {a b c : ℝ} {M T : ℕ}

def Accurate (M : ℕ) : Prop := ∀ n : ℕ, (M:ℝ) ≤ ((n:ℝ)+1)^2 →
    0 < n ∧ precision M ≤ n ∧ |Chebyshev.theta n - (n:ℝ)| * precision M ≤ n

theorem count (hu : Accurate M) (ha : 1/3 ≤ a) (hab : a < b) (hb : b ≤ 1)
    (hp : 0 < precision M) (hd : 3 ≤ (1-c)*(b-a)*precision M)
    {u : ℝ} (ux : 0 < u) (big : (M:ℝ) ≤ (u/3)^2) :
    c*(b-a)*u ≤ ((band a b u).card:ℝ) * log u := by
  have ap : 0 < a := by linarith
  let L := ⌊a*u⌋₊
  let U := ⌊b*u⌋₊
  have lu : L ≤ U := Nat.floor_mono (mul_le_mul_of_nonneg_right hab.le ux.le)
  have ll : (L:ℝ) ≤ a*u := Nat.floor_le (by positivity)
  have lb : u/3 ≤ (L:ℝ)+1 := by
    exact le_trans (by linarith only [mul_le_mul_of_nonneg_right ha ux.le] : u/3 ≤ a*u)
      (Nat.lt_floor_add_one _).le
  have ub : (U:ℝ) ≤ u := (Nat.floor_le (mul_pos (ap.trans hab) ux).le).trans
    (mul_le_of_le_one_left ux.le hb)
  have lb' := (Nat.cast_le.mpr lu : (L:ℝ) ≤ U).trans ub
  obtain ⟨_,hs,hL⟩ := hu L (big.trans (pow_le_pow_left₀ (by positivity) lb _))
  obtain ⟨up,_,hU⟩ := hu U (big.trans (pow_le_pow_left₀ (by positivity)
    (lb.trans (by gcongr)) _))
  have sub : L.primesLE ⊆ U.primesLE := fun p h =>
    Nat.mem_primesLE.mpr ⟨(Nat.mem_primesLE.mp h).1.trans lu,(Nat.mem_primesLE.mp h).2⟩
  have card : ((band a b u).card:ℝ) = (U.primeCounting:ℝ) - L.primeCounting := by
    unfold band
    rw [card_sdiff_of_subset sub,Nat.cast_sub (card_le_card sub),
      Nat.primesLE_card_eq_primeCounting,Nat.primesLE_card_eq_primeCounting]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left
    (log_le_log (by exact_mod_cast up) ub) (Nat.cast_nonneg _))
  rw [card]
  refine le_trans ?_ (Scheme10Mass.theta_window lu)
  have lo := (mul_le_mul_of_nonneg_right (neg_le_abs (Chebyshev.theta U-(U:ℝ))) hp.le).trans
    (hU.trans ub)
  have hi := (mul_le_mul_of_nonneg_right (le_abs_self (Chebyshev.theta L-(L:ℝ))) hp.le).trans
    (hL.trans lb')
  have fl : b*u < (U:ℝ)+1 := Nat.lt_floor_add_one _
  apply le_of_mul_le_mul_right _ hp
  linarith only [lo,hi,mul_le_mul_of_nonneg_right ll hp.le,
    mul_le_mul_of_nonneg_right fl.le hp.le,hs.trans lb',mul_le_mul_of_nonneg_right hd ux.le]

theorem many_holes (ha : 1/3 ≤ a) (hab : a < b) (hb : b ≤ 1)
    (hc : 0 < c) (hu : Accurate M) (hp : 0 < precision M)
    (hd : 3 ≤ (1-c)*(b-a)*precision M) (hT : (3*T)^2 < M) : 
    ∃ H : Finset ℕ, (∀ n ∈ H, a*M < (n:ℝ) ∧ (n:ℝ) ≤ b*M ∧
        ∃ p : ℕ, p.Prime ∧ p ∣ n ∧ M < 3*T*p) ∧
        c*(b-a)*M*log (T+1:ℝ) ≤ (H.card:ℝ)*log M := by
  have ap : 0 < a := (by norm_num : (0:ℝ)<1/3).trans_le ha
  let B := fun j : ℕ => band a b ((M:ℝ)/j)
  let S : Finset ((_:ℕ) × ℕ) := (Icc 1 T).sigma B
  let f : ((_:ℕ) × ℕ) → ℕ := fun z => z.1*z.2
  have good : ∀ z ∈ S, 0 < z.1 ∧ z.1 ≤ T ∧ z.2.Prime ∧
      a*M < (f z:ℝ) ∧ (f z:ℝ) ≤ b*M ∧ M < 3*T*z.2 := by
    intro z hz
    obtain ⟨hj,hp⟩ := mem_sigma.mp hz
    obtain ⟨jp,jt⟩ := mem_Icc.mp hj
    have pos : (0:ℝ) < z.1 := by exact_mod_cast (show 0 < z.1 from jp)
    obtain ⟨pr,lo,hi⟩ := band_mem ap hab (by positivity : (0:ℝ) ≤ M/z.1) hp
    rw [← mul_div_assoc,div_lt_iff₀ pos,mul_comm (z.2:ℝ),← Nat.cast_mul] at lo
    rw [← mul_div_assoc,le_div_iff₀ pos,mul_comm (z.2:ℝ),← Nat.cast_mul] at hi
    have ml : M < 3*(z.1*z.2) := by
      have k : (M:ℝ) < 3*↑(z.1*z.2) := by
        linarith only [lo,mul_le_mul_of_nonneg_right ha (Nat.cast_nonneg M)]
      exact_mod_cast k
    rw [← mul_assoc] at ml
    exact ⟨jp,jt,pr,lo,hi,ml.trans_le (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ jt))⟩
  have inj : Set.InjOn f ↑S := by
    rintro ⟨i,p⟩ ha' ⟨j,q⟩ hb' he
    obtain ⟨_,_,pp,_,_,lp⟩ := good _ ha'
    obtain ⟨jp,jt,pq,_,_,_⟩ := good _ hb'
    change i*p = j*q at he
    change M < 3*T*p at lp
    have tp : T < p := by
      by_contra! bad
      nlinarith only [lp,hT,Nat.mul_le_mul_left (3*T) bad,Nat.zero_le (T*T)]
    have dv : p ∣ j*q := he ▸ dvd_mul_left _ _
    have eq : p = q := (Nat.prime_dvd_prime_iff_eq pp pq).mp
      ((pp.dvd_mul.mp dv).resolve_left fun hd => tp.not_ge ((Nat.le_of_dvd jp hd).trans jt))
    subst q
    rw [Nat.mul_right_cancel pp.pos he]
  refine ⟨S.image f,?_,?_⟩
  · intro n hn
    obtain ⟨z,hz,rfl⟩ := mem_image.mp hn
    obtain ⟨_,_,pp,lo,hi,lp⟩ := good z hz
    exact ⟨lo,hi,z.2,pp,dvd_mul_left _ _,lp⟩
  · have hh := log_add_one_le_harmonic T
    simp only [harmonic_eq_sum_Icc,Rat.cast_sum,Rat.cast_inv,Rat.cast_natCast,
      Nat.cast_add,Nat.cast_one] at hh
    have ba := sub_pos.mpr hab
    refine le_trans (mul_le_mul_of_nonneg_left hh (by positivity)) ?_
    rw [card_image_iff.mpr inj,show S = (Icc 1 T).sigma B from rfl,
      card_sigma,Nat.cast_sum,Finset.sum_mul,Finset.mul_sum]
    refine sum_le_sum fun j hj => ?_
    obtain ⟨jp,jt⟩ := mem_Icc.mp hj
    have j₁ : 1 ≤ (j:ℝ) := by exact_mod_cast jp
    have mp : 0 < (M:ℝ) := by exact_mod_cast (show 0 < M by omega)
    have jp' := zero_lt_one.trans_le j₁
    have large : (M:ℝ) ≤ (M/j/3:ℝ)^2 := by
      rw [show (M/j/3:ℝ) = M/(j*3:ℝ) by ring,div_pow]
      apply (le_div_iff₀ (by positivity)).mpr
      rw [sq (M:ℝ)]
      apply mul_le_mul_of_nonneg_left _ mp.le
      have hh : ((3:ℝ)*T)^2 < M := by exact_mod_cast hT
      rw [mul_comm (j:ℝ)]
      exact le_trans (by gcongr) hh.le
    rw [← div_eq_mul_inv,mul_div_assoc]
    exact (count hu ha hab hb hp hd (div_pos mp jp') large).trans
      (mul_le_mul_of_nonneg_left (log_le_log (div_pos mp jp') (div_le_self mp.le j₁))
        (Nat.cast_nonneg _))

end
end Erdos287.Scheme13MovingBands
