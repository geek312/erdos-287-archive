import Erdos287.Scheme11EntropyLock

/-! Omitted denominators in any fixed proportional interval above M/3.
The count is simultaneous for all exceptional sets of maximum M. -/
namespace Erdos287.Scheme12Bands
open Finset Filter Real Scheme11Truncation Scheme9Paths
noncomputable section

variable {a b c : ℝ}

private def band (a b x : ℝ) : Finset ℕ :=
  (⌊b*x⌋₊).primesLE \ (⌊a*x⌋₊).primesLE

private theorem band_mem (ha : 0 < a) (hab : a < b) {x : ℝ} (hx : 0 ≤ x)
    {p : ℕ} (hp : p ∈ band a b x) :
    p.Prime ∧ a*x < p ∧ (p:ℝ) ≤ b*x := by
  obtain ⟨h,hn⟩ := mem_sdiff.mp hp
  obtain ⟨u,pr⟩ := Nat.mem_primesLE.mp h
  have l : ⌊a*x⌋₊ < p := lt_of_not_ge fun h => hn (Nat.mem_primesLE.mpr ⟨h,pr⟩)
  exact ⟨pr,(Nat.floor_lt (mul_nonneg ha.le hx)).mp l,
    (Nat.le_floor_iff (mul_nonneg (ha.trans hab).le hx)).mp u⟩

/-- With real dilations the same lower threshold applies to every
quotient M/j. The endpoint at b costs at most one unit of length. -/
private theorem band_count (ha : 0 < a) (hab : a < b) (hb : b ≤ 1) (hc : c < 1) :
    ∀ᶠ x : ℝ in atTop, c*(b-a)*x ≤ ((band a b x).card:ℝ) * log x := by
  let ε := (1-c)*(b-a)/4
  have ep : 0 < ε := div_pos (mul_pos (sub_pos.mpr hc) (sub_pos.mpr hab)) (by norm_num)
  obtain ⟨N,h⟩ := eventually_atTop.mp (Scheme10Mass.theta_error ep)
  filter_upwards [eventually_gt_atTop 0,eventually_ge_atTop (1/ε),
    eventually_ge_atTop (((N:ℝ)+1)/a)] with x xp hε hN
  let L := ⌊a*x⌋₊
  let U := ⌊b*x⌋₊
  have ls : (N:ℝ)+1 ≤ a*x := by rw [mul_comm]; exact (div_le_iff₀ ha).mp hN
  have nl : N+1 ≤ L := Nat.le_floor (by push_cast; exact ls)
  have lu : L ≤ U := Nat.floor_mono (mul_le_mul_of_nonneg_right hab.le xp.le)
  have up : 0 < U := by omega
  have ll : (L:ℝ) ≤ a*x := Nat.floor_le (by positivity)
  have ux : (U:ℝ) ≤ x := (Nat.floor_le (mul_pos (ha.trans hab) xp).le).trans
    (mul_le_of_le_one_left xp.le hb)
  have sub : L.primesLE ⊆ U.primesLE := fun p hp =>
    Nat.mem_primesLE.mpr ⟨(Nat.mem_primesLE.mp hp).1.trans lu,(Nat.mem_primesLE.mp hp).2⟩
  have card : ((band a b x).card:ℝ) = (U.primeCounting:ℝ) - L.primeCounting := by
    unfold band
    rw [card_sdiff_of_subset sub,Nat.cast_sub (card_le_card sub),
      Nat.primesLE_card_eq_primeCounting,Nat.primesLE_card_eq_primeCounting]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left
    (log_le_log (by exact_mod_cast up) ux) (Nat.cast_nonneg _))
  rw [card]
  refine le_trans ?_ (Scheme10Mass.theta_window lu)
  have lo := (abs_le.mp (h U (by omega))).1
  have hi := (abs_le.mp (h L (by omega))).2
  have eu := mul_le_mul_of_nonneg_left ux ep.le
  have el := mul_le_mul_of_nonneg_left ((Nat.cast_le.mpr lu).trans ux) ep.le
  have e₁ := (div_le_iff₀ ep).mp hε
  have floor : b*x < (U:ℝ)+1 := Nat.lt_floor_add_one _
  have balance : c*(b-a)*x = b*x-a*x-4*ε*x := by unfold ε; ring
  linarith only [lo,hi,ll,eu,el,e₁,floor,balance]

/-- For each multiplier, primes are counted in a separate dilated
interval. The large prime exceeds the entire range of multipliers. -/
theorem many_holes (ha : 1/3 ≤ a) (hab : a < b) (hb : b ≤ 1)
    (hc : 0 < c) (hc1 : c < 1) :
    ∃ N₀ : ℕ, ∀ M T : ℕ, 0 < T → N₀*T ≤ M → (3*T)^2 < M →
      ∃ H : Finset ℕ, (∀ n ∈ H, a*M < (n:ℝ) ∧ (n:ℝ) ≤ b*M ∧
        ∃ p : ℕ, p.Prime ∧ p ∣ n ∧ M < 3*T*p) ∧
        c*(b-a)*M*log (T+1:ℝ) ≤ (H.card:ℝ)*log M := by
  have ap : 0 < a := (by norm_num : (0:ℝ)<1/3).trans_le ha
  obtain ⟨X,hw⟩ := eventually_atTop.mp (band_count ap hab hb hc1)
  obtain ⟨N,hN⟩ := exists_nat_gt X
  refine ⟨N,fun M T _ hM hT => ?_⟩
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
    have lb : (N:ℝ) ≤ M/(j:ℝ) := (le_div_iff₀ jp').mpr
      (by exact_mod_cast (Nat.mul_le_mul_left N jt).trans hM)
    rw [← div_eq_mul_inv,mul_div_assoc]
    exact (hw _ (hN.le.trans lb)).trans
      (mul_le_mul_of_nonneg_left (log_le_log (div_pos mp jp') (div_le_self mp.le j₁))
        (Nat.cast_nonneg _))

private theorem log_trunc {d : ℝ} (hc : c < d) (hd : 0 < d) :
    ∀ᶠ M : ℕ in atTop, c*log (log M) ≤ d*log (trunc M + 1:ℝ) := by
  have mt : Tendsto (fun M : ℕ => (M:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have ll : Tendsto (fun M : ℕ => log (log M)) atTop atTop :=
    tendsto_log_atTop.comp (tendsto_log_atTop.comp mt)
  filter_upwards [eventually_gt_atTop 1, ll.eventually_ge_atTop (d*log 20/(d-c))]
    with M hm h
  have pos : 0 < log (M:ℝ) := log_pos (by exact_mod_cast hm)
  have low := (div_le_iff₀ (sub_pos.mpr hc)).mp h
  have hi : log M/20 < (trunc M:ℝ)+1 := Nat.lt_floor_add_one _
  have l := log_le_log (by positivity) hi.le
  rw [log_div pos.ne' (by norm_num)] at l
  linarith only [low,mul_le_mul_of_nonneg_left l hd.le]

/-- The lower endpoint 1/3 suffices, since every counted integer jp is
strictly greater than M/3, and hence p exceeds M/(3T). -/
theorem band_holes_third (ha : 1/3 ≤ a) (hab : a < b) (hb : b ≤ 1) (hc : 0 < c) (hc1 : c < 1) :
    ∀ᶠ M : ℕ in atTop, ∃ H : Finset ℕ,
      (∀ n ∈ H, a*M < (n:ℝ) ∧ (n:ℝ) ≤ b*M) ∧
      c*(b-a)*M*rate M ≤ (H.card:ℝ) ∧
      ∀ A : Finset ℕ, ∀ h : IsExceptionalSet A, A.max' h.nonempty = M → Disjoint H A := by
  obtain ⟨d,cd,d₁⟩ := exists_between hc1
  have dp := hc.trans cd
  obtain ⟨N,hN⟩ := many_holes ha hab hb dp d₁
  filter_upwards [scales N,log_trunc cd dp,eventually_gt_atTop 1] with M s l hm
  obtain ⟨tp,ts,small,empty,_⟩ := s
  obtain ⟨H,hi,hn⟩ := hN M (trunc M) tp ts small
  refine ⟨H,fun n h => ⟨(hi n h).1,(hi n h).2.1⟩,?_,?_⟩
  · unfold rate
    rw [← mul_div_assoc,div_le_iff₀ (log_pos (by exact_mod_cast hm : 1 < (M:ℝ)))]
    have bound := mul_le_mul_of_nonneg_right l
      (mul_nonneg (sub_nonneg.mpr hab.le) (Nat.cast_nonneg M))
    exact le_trans (by linarith only [bound]) hn
  · intro A h e
    refine disjoint_left.mpr fun n hh hn' => ?_
    obtain ⟨p,hp,dv,lo⟩ := (hi n hh).2.2
    have large : M / (3*trunc M) < p := (Nat.div_lt_iff_lt_mul (by omega)).mpr
      (by rw [mul_comm p]; exact lo)
    have v := entropy_of_hit (A:=A) (fun k hk =>
      ⟨lt_of_lt_of_le (by decide : 0 < 2) (h.two_le k hk),e ▸ A.le_max' k hk⟩)
      h.sum_inv_eq_one (by omega) small hp large hn' dv
    rw [empty] at v
    exact notMem_empty _ v

theorem band_holes (ha : exp (-1) < a) (hab : a < b) (hb : b ≤ 1)
    (hc : 0 < c) (hc1 : c < 1) :
    ∀ᶠ M : ℕ in atTop, ∃ H : Finset ℕ,
      (∀ n ∈ H, a*M < (n:ℝ) ∧ (n:ℝ) ≤ b*M) ∧
      c*(b-a)*M*rate M ≤ (H.card:ℝ) ∧
      ∀ A : Finset ℕ, ∀ h : IsExceptionalSet A, A.max' h.nonempty = M → Disjoint H A := by
  have threshold : 1/3 ≤ exp (-1) := by
    rw [exp_neg,← one_div]
    exact one_div_le_one_div_of_le (exp_pos _) (by linarith only [exp_one_lt_d9])
  exact band_holes_third (threshold.trans ha.le) hab hb hc hc1

end
end Erdos287.Scheme12Bands
