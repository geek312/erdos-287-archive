import Erdos287GapTheory.UniformLevel

/-! Uniform remainders on the moving 400-site tree. Fix the multiplicity
parameter before the tree is chosen. Thus the BV constant is independent
of the indexing type, the tree, the slope and the particular test data. -/

namespace Erdos287GapTheory.AffineSieve
open Finset Filter LocalModel ElliottHalberstamConjecture
open scoped Topology Classical
set_option maxRecDepth 8000
set_option maxHeartbeats 1200000
noncomputable section

private theorem harmonic_small {N T : ℕ} (_hn : 0<N) (hL : 10≤Real.log N)
    (ht : 1≤T) (htn : T≤N) :
    0≤(harmonic T:ℝ) ∧ (harmonic T:ℝ)≤(Real.log N)^2 := by
  have pos : 0<(T:ℝ) := by exact_mod_cast ht
  constructor
  · exact (Real.log_nonneg (show 1≤((T+1:ℕ):ℝ) by exact_mod_cast Nat.le_add_left 1 T)).trans
      (log_add_one_le_harmonic T)
  · exact (harmonic_le_one_add_log T).trans (by
      have ht' := Real.log_le_log pos (show (T:ℝ) ≤ N by exact_mod_cast htn)
      nlinarith)

private theorem mass_bound {N T : ℕ} (P : ℕ) (hn : 0<N) (hL : 10≤Real.log N)
    (ht : 1≤T) (htn : T≤N) : 0 ≤ sieveMass P T ∧ sieveMass P T ≤ (Real.log N)^4 := by
  obtain ⟨hpos,hle⟩ := harmonic_small hn hL ht htn
  unfold sieveMass
  rw [Nat.floor_natCast]
  refine ⟨sum_nonneg (fun _ _ => by positivity), ?_⟩
  calc
    _ ≤ ∑ d ∈ Icc 1 T, (1:ℝ)/d.totient := by
      simp only [one_div]
      exact sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => by positivity)
    _ ≤ (harmonic T:ℝ)^2 := OAI.LargePrimeGaps.sum_totient_reciprocal_le T
    _ ≤ ((Real.log N)^2)^2 := pow_le_pow_left₀ hpos hle _
    _ = _ := by ring

private theorem coeff_envelope {N T : ℕ} (P : ℕ) (hn : 0<N) (hL : 10≤Real.log N)
    (ht : 1≤T) (htn : T≤N) :
    0 ≤ (10:ℝ)^61*((1+Real.log T)^2)^400*(sieveMass P T)^400 ∧
    (10:ℝ)^61*((1+Real.log T)^2)^400*(sieveMass P T)^400 ≤ (Real.log N)^3261 := by
  obtain ⟨hpos,hle⟩ := mass_bound P hn hL ht htn
  have hlt : 0≤Real.log T := Real.log_nonneg (by exact_mod_cast ht)
  have hlt' : Real.log T ≤ Real.log N :=
    Real.log_le_log (by exact_mod_cast ht) (by exact_mod_cast htn)
  have hh : (1+Real.log T)^2 ≤ (Real.log N)^4 := by
    rw [show (4:ℕ)=2*2 by rfl,pow_mul]
    exact pow_le_pow_left₀ (by linarith) (by nlinarith) _
  refine ⟨by positivity,?_⟩
  calc
    _ ≤ (Real.log N)^61*((Real.log N)^4)^400*((Real.log N)^4)^400 := by gcongr
    _ = _ := by rw [← pow_mul,← pow_add,← pow_add]

private theorem real_endpoint {s H x y L C X : ℝ} {j r : ℕ}
    (hx : 0≤x) (hx' : x ≤ L^5*X) (hX : 0≤X)
    (hl : 10≤L) (hy : L ≤ y) (_hc : 0<C) (hc' : C ≤ L)
    (hh : 0≤H) (hh' : H ≤ L^2)
    (hs : s^2 ≤ (C*x/y^(12+2*j+2*r))*(3*x*H^j)) :
    s ≤ X/L^r := by
  have lp : 0<L := by linarith
  have yp : 0<y := by linarith
  apply le_of_sq_le_sq _ (by positivity)
  apply hs.trans
  calc
    _ ≤ (L*(L^5*X)/L^(12+2*j+2*r))*(L*(L^5*X)*(L^2)^j) := by
      have : (3:ℝ)≤L := by linarith
      gcongr
    _ = (X/L^r)^2 := by
      rw [pow_add,pow_add, pow_mul L 2 j, mul_comm 2 r, pow_mul L r 2]
      field_simp

private theorem support_cut {N : ℕ} (hn : 1≤N) :
    let T := ⌊(N:ℝ)^(489/2000:ℝ)⌋₊
    1≤T ∧ T≤N ∧ T^2≤N ∧ ((T:ℝ)^2 ≤ (N:ℝ)^(489/1000:ℝ)) := by
  intro T
  have hN : (1:ℝ)≤N := by exact_mod_cast hn
  have hu := Nat.floor_le (Real.rpow_nonneg (Nat.cast_nonneg N) (489/2000:ℝ))
  have h2 : (T:ℝ)^2 ≤ (N:ℝ)^(489/1000:ℝ) := by
    apply (pow_le_pow_left₀ (Nat.cast_nonneg T) hu 2).trans_eq
    rw [← Real.rpow_natCast,← Real.rpow_mul (Nat.cast_nonneg N)]
    norm_num
  refine ⟨(Nat.le_floor_iff (Real.rpow_nonneg (Nat.cast_nonneg N) _)).mpr (by rw [Nat.cast_one]; exact Real.one_le_rpow hN (by norm_num)),?_,?_,h2⟩
  · exact_mod_cast hu.trans (Real.rpow_le_self_of_one_le hN (by norm_num))
  · exact_mod_cast h2.trans (Real.rpow_le_self_of_one_le hN (by norm_num))

private theorem endpoints_small {N W a x : ℕ} (hn : 1≤N) (hL : 10≤Real.log N)
    (hw : (W:ℝ)≤(Real.log N)^4) (ha : 0<a) (haw : a≤W)
    (hx : x∈({a*N,a*(8*N/5)+1}:Finset ℕ)) :
    N≤x ∧ (x:ℝ)≤(Real.log N)^5*N := by
  have hN := Nat.le_mul_of_pos_left N ha
  have hi : a*(8*N/5) ≤ a*(2*N) := Nat.mul_le_mul_left _ (by omega)
  have lo : a*N ≤ a*(8*N/5) := Nat.mul_le_mul_left _ (by omega)
  rw [← mul_assoc,mul_comm a 2,mul_assoc] at hi
  have h : N≤x ∧ x≤3*(a*N) := by
    simp only [mem_insert,mem_singleton] at hx
    rcases hx with rfl|rfl <;> omega
  refine ⟨h.1,?_⟩
  have ha' : (a:ℝ)≤(Real.log N)^4 := (Nat.cast_le.mpr haw).trans hw
  calc
    _ ≤ (3:ℝ)*(a*N) := by exact_mod_cast h.2
    _ ≤ Real.log N*((Real.log N)^4*N) := by
      have : (3:ℝ)≤Real.log N := by linarith
      gcongr
    _ = _ := by ring

/-- The BV constant is obtained at one numerical multiplicity, so the
result is uniform even when the map defining the constellation varies. -/
theorem endpoint_BV_400 (r : ℕ) : ∀ᶠ N : ℕ in atTop,
    ∀ (d₀ : ℕ) (q : ℕ → ℕ) (W a x : ℕ), 0<W → (W:ℝ) ≤ (Real.log N)^4 →
    0<a → a≤W → x∈({a*N,a*(8*N/5)+1} : Finset ℕ) →
    ∀ (m : Constellation.D q d₀),
    let P := preMod W (smallCut N)
    let T := ⌊(N:ℝ)^(489/2000:ℝ)⌋₊
    (∑ v ∈ (eligiblePairs m T P).image jointMod,
       (1200:ℝ)^v.primeFactors.card * E x (a*P*v)) ≤ (N:ℝ)/(Real.log N)^r := by
  let j : ℕ := 2*1200^2
  let b : ℕ := 12+2*j+2*r
  have hb : 0<(b:ℝ) := by exact_mod_cast (by dsimp [b]; omega : 0<b)
  obtain ⟨C,hC,bv⟩ := squarefree_weighted_BV b hb 1200
  have tend := Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [uniform_endpoint_level, tend.eventually_ge_atTop 10,
    tend.eventually_ge_atTop C, eventually_ge_atTop (3:ℕ)] with N cuts hL hC' hN
  intro d₀ q W a x hw scale ha ha' hx m P T
  have info := endpoints_small (by omega) hL scale ha ha' hx
  have cu := cuts W a hw scale ha ha' x hx
  let S := (eligiblePairs m T P).image jointMod
  have good (v : ℕ) (hv : v ∈ S) : Squarefree v ∧ v ≤ T^2 := by
    obtain ⟨z,hz,rfl⟩ := mem_image.mp hv
    obtain ⟨hz₁,hz₂⟩ := mem_filter.mp hz
    obtain ⟨hd,he⟩ := mem_product.mp hz₁
    have hs := modulus_specs hd he hz₂.1
    exact ⟨hs.1,hs.2.1⟩
  have hp : 0<P := Nat.mul_pos (prod_pos fun _ hv => Nat.pos_of_mem_primeFactors hv)
    (primorial_pos _)
  have hd := Nat.mul_pos ha hp
  have h := bv x (lt_of_lt_of_le hN info.1) (a*P) (T^2) hd S
    (fun v hv => mem_Icc.mpr ⟨Nat.pos_of_ne_zero (good v hv).1.ne_zero,(good v hv).2⟩)
    (fun v hv => (good v hv).1)
    (fun v hv => mem_Icc.mpr ⟨Nat.mul_pos hd (Nat.pos_of_ne_zero (good v hv).1.ne_zero),
      (Nat.mul_le_mul_left _ (good v hv).2).trans cu.1⟩)
    (fun v hv => (Nat.mul_le_mul_left _ (good v hv).2).trans cu.2)
  rw [Real.rpow_natCast] at h
  have hc := support_cut (show 1≤N by omega)
  have hh := harmonic_small (show 0<N by omega) hL (one_le_pow₀ hc.1 (n:=2)) hc.2.2.1
  have hy := Real.log_le_log (show 0<(N:ℝ) by exact_mod_cast (by omega : 0<N))
    (Nat.cast_le.mpr info.1)
  have ans := real_endpoint (r:=r) (j:=j) (Nat.cast_nonneg x) info.2 (Nat.cast_nonneg N)
    hL hy hC hC' hh.1 hh.2 h
  simpa only [S, Nat.cast_ofNat, mul_comm (E x _)] using ans

private theorem combine_prime {L X : ℝ} {r : ℕ} (hl : 10≤L) (hx : 0≤X) :
    (L^3261)^2*(X/L^(r+6523)+X/L^(r+6523)) ≤ X/L^r := by
  have hp : 0<L := by linarith
  rw [← add_div, ← mul_div_assoc, pow_add, mul_comm (L^r), ← div_div]
  refine div_le_div_of_nonneg_right ((div_le_iff₀ (by positivity : 0<L^6523)).mpr ?_)
    (by positivity)
  rw [← pow_mul, show 3261*2=6522 by rfl,show (6523:ℕ)=6522+1 by rfl,pow_succ]
  calc
    _ = X*(L^6522*2) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (by linarith) (by positivity)) hx

/-- Actual weighted prime counts minus the principal algebraic form.
The slope, tree, coordinate and bounded test data may all depend on N. -/
theorem aux_prime_remainder_400 (d₀ : ℕ) (hdim : d₀=399) (A : ℕ) : ∀ᶠ N : ℕ in atTop,
    ∀ (q : ℕ → ℕ) (W : ℕ), (∀ i, 100 ≤ q i) → 0<W → (W:ℝ) ≤ (Real.log N)^4 →
    Constellation.lcmSet (Constellation.D q d₀) ∣ W →
    ∀ (m : Constellation.D q d₀) (y : (Constellation.D q d₀ → ℕ) → ℝ),
    let P := preMod W (smallCut N)
    let T := ⌊(N:ℝ)^(489/2000:ℝ)⌋₊
    (∀ r ∈ support T P, |y r| ≤ 10^61) →
    let S := support T P
    let l := coefficients T P y
    let f := fun i : Constellation.D q d₀ => W/i.val
    let a := f m
    let U := a*(8*N/5)+1
    let L := a*N
    let D := a*P
    let g := fun n => if (form f m n).Prime then (1:ℝ) else 0
    |(∑ n∈window N,(if P∣n then g n else 0)*weight f S l n) -
      (((U.primeCounting:ℝ)-L.primeCounting)/(D.totient:ℝ))*algebraic l (primeKernel m) T P| ≤
      (N:ℝ)/(Real.log N)^A := by
  have tend := Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [endpoint_BV_400 (A+6523), tend.eventually_ge_atTop 10,
    eventually_ge_atTop (1:ℕ)] with N bv hL hn
  intro q W hq hw scale hd m y P T hy S l f a U L D g
  have hc : Fintype.card (Constellation.D q d₀) = 400 := by
    rw [Fintype.card_coe,Constellation.card_D hq,hdim]
  obtain ⟨ht,htn,_⟩ := support_cut hn
  have hlt : ∀ d ∈ S, |l d| ≤ (Real.log N)^3261 := by
    intro d h
    have b := coefficient_bound (by norm_num : (0:ℝ) ≤ 10^61) hy h
    rw [hc] at b
    exact b.trans (coeff_envelope P hn hL ht htn).2
  have md := (Constellation.member_dvd m.property).trans hd
  have ha : 0<a := Nat.div_pos (Nat.le_of_dvd hw md) (Nat.pos_of_dvd_of_pos md hw)
  have ends := fun x hx => bv d₀ q W a x hw scale ha (Nat.div_le_self _ _) hx m
  have hlog : 0<Real.log N := lt_of_lt_of_le (by norm_num : (0:ℝ)<10) hL
  have main := projected_prime_remainder (D₀:=smallCut N) (T:=T) hw hd htn m l
    (pow_nonneg hlog.le _) hlt
  dsimp only at main
  rw [hc,Nat.cast_ofNat,show (3:ℝ)*400=1200 by norm_num] at main
  simp_rw [mul_add, sum_add_distrib] at main
  exact main.trans ((mul_le_mul_of_nonneg_left
    (add_le_add (ends U (by simp [U])) (ends L (by simp [L]))) (sq_nonneg _)).trans
    (combine_prime hL (Nat.cast_nonneg N)))

theorem prime_remainder_400 (A : ℕ) : ∀ᶠ N : ℕ in atTop,
    ∀ (q : ℕ → ℕ) (W : ℕ), (∀ i, 100 ≤ q i) → 0<W → (W:ℝ) ≤ (Real.log N)^4 →
    Constellation.lcmSet (Constellation.D q 399) ∣ W →
    ∀ (m : Constellation.D q 399) (y : (Constellation.D q 399 → ℕ) → ℝ),
    let P := preMod W (smallCut N)
    let T := ⌊(N:ℝ)^(489/2000:ℝ)⌋₊
    (∀ r ∈ support T P, |y r| ≤ 10^61) →
    let S := support T P
    let l := coefficients T P y
    let f := fun i : Constellation.D q 399 => W/i.val
    let a := f m
    let U := a*(8*N/5)+1
    let L := a*N
    let D := a*P
    let g := fun n => if (form f m n).Prime then (1:ℝ) else 0
    |(∑ n∈window N,(if P∣n then g n else 0)*weight f S l n) -
      (((U.primeCounting:ℝ)-L.primeCounting)/(D.totient:ℝ))*algebraic l (primeKernel m) T P| ≤
      (N:ℝ)/(Real.log N)^A :=
  aux_prime_remainder_400 399 rfl A

private theorem ordinary_numeric {N L T H B : ℝ} {A : ℕ} (hL : 10≤L)
    (ht : 0≤T) (hh : 0≤H) (hh' : H≤L^2) (hb : 0≤B) (hb' : B≤L^3261)
    (cap : L^(8123+A)*T^2 ≤ N) :
    2*((T*H^400)*B)^2 ≤ N/L^A := by
  have hp : 0<L := by linarith
  apply (le_div_iff₀ (by positivity)).mpr
  calc
    _ ≤ L*((T*(L^2)^400)*L^3261)^2*L^A := by
      have : (2:ℝ)≤L := by linarith
      gcongr
    _ = L^(8123+A)*T^2 := by ring
    _ ≤ _ := cap

/-- Uniform ordinary moment estimate at the actual cutoff. -/
theorem aux_ordinary_remainder_400 (d₀ : ℕ) (hdim : d₀=399) (A : ℕ) : ∀ᶠ N : ℕ in atTop,
    ∀ (q : ℕ → ℕ) (W : ℕ), (∀ i, 100 ≤ q i) → 0<W → (W:ℝ) ≤ (Real.log N)^4 →
    Constellation.lcmSet (Constellation.D q d₀) ∣ W →
    ∀ (y : (Constellation.D q d₀ → ℕ) → ℝ),
    let P := preMod W (smallCut N)
    let T := ⌊(N:ℝ)^(489/2000:ℝ)⌋₊
    (∀ r ∈ support T P, |y r| ≤ 10^61) →
    let S := support T P
    let l := coefficients T P y
    let f := fun i : Constellation.D q d₀ => W/i.val
    |(∑ n∈window N, (if P∣n then (1:ℝ) else 0)*weight f S l n) -
      (3*(N:ℝ)/(5*P))*algebraic l ordinaryKernel T P| ≤
      (N:ℝ)/(Real.log N)^A := by
  have cast : Tendsto (fun n : ℕ => (n:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  filter_upwards [cast.eventually (modulus_budget ((8123+A:ℕ):ℝ)),
    (Real.tendsto_log_atTop.comp cast).eventually_ge_atTop 10,
    eventually_ge_atTop (1:ℕ)] with N budget hL hn
  intro q W hq hw _scale hd y P T hy S l f
  obtain ⟨ht,htn,_,ht2⟩ := support_cut hn
  have hlog : 0<Real.log N := lt_of_lt_of_le (by norm_num : (0:ℝ)<10) hL
  rw [Real.rpow_natCast] at budget
  have hcap : (Real.log N)^(8123+A)*(T:ℝ)^2 ≤ (N:ℝ) :=
    (mul_le_mul_of_nonneg_left ht2 (pow_nonneg hlog.le _)).trans
      (budget.trans (Real.rpow_le_self_of_one_le (by exact_mod_cast hn) (by norm_num)))
  obtain ⟨hh,hh'⟩ := harmonic_small hn hL ht htn
  obtain ⟨hb,hb'⟩ := coeff_envelope P hn hL ht htn
  have main := first_moment_remainder (N:=N) (D₀:=smallCut N) (T:=T) hw hd
    (by norm_num : (0:ℝ) ≤ 10^61) hy
  dsimp only at main
  have hc : Fintype.card (Constellation.D q d₀) = 400 := by
    rw [Fintype.card_coe,Constellation.card_D hq,hdim]
  rw [hc] at main
  exact main.trans (ordinary_numeric hL (Nat.cast_nonneg T) hh hh' hb hb' hcap)

theorem ordinary_remainder_400 (A : ℕ) : ∀ᶠ N : ℕ in atTop,
    ∀ (q : ℕ → ℕ) (W : ℕ), (∀ i, 100 ≤ q i) → 0<W → (W:ℝ) ≤ (Real.log N)^4 →
    Constellation.lcmSet (Constellation.D q 399) ∣ W →
    ∀ (y : (Constellation.D q 399 → ℕ) → ℝ),
    let P := preMod W (smallCut N)
    let T := ⌊(N:ℝ)^(489/2000:ℝ)⌋₊
    (∀ r ∈ support T P, |y r| ≤ 10^61) →
    let S := support T P
    let l := coefficients T P y
    let f := fun i : Constellation.D q 399 => W/i.val
    |(∑ n∈window N, (if P∣n then (1:ℝ) else 0)*weight f S l n) -
      (3*(N:ℝ)/(5*P))*algebraic l ordinaryKernel T P| ≤
      (N:ℝ)/(Real.log N)^A :=
  aux_ordinary_remainder_400 399 rfl A

end
end Erdos287GapTheory.AffineSieve
