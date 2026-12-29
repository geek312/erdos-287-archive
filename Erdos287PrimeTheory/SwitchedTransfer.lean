import Erdos287PrimeTheory.DyadicChen
import Erdos287PrimeTheory.Distribution

/-! Exact reindexing of the switched part of the dyadic Chen sieve. -/
namespace Erdos287PrimeTheory.Chen
abbrev Triple := ℕ × ℕ × ℕ

def tripleProduct (a : Triple) : ℕ := a.1*a.2.1*a.2.2
def recoveredPrime (a : Triple) : ℕ := (tripleProduct a+1)/2

/-- The inequalities describe the triangle before taking logarithmic coordinates.
Weak s≤t includes the repeated largest factor. -/
def InSwitchTriangle (N r s t : ℕ) : Prop :=
  r.Prime ∧ s.Prime ∧ t.Prime ∧ r ≤ s ∧ s ≤ t ∧
  2*N ≤ r^10 ∧ r^3 < 2*N ∧ 2*N ≤ s^3 ∧
  N ≤ r*s*t ∧ r*s*t < 2*N ∧ r*s^2 < 2*N ∧ r*s*t % 4 = 1

instance (N r s t : ℕ) : Decidable (InSwitchTriangle N r s t) := by
  unfold InSwitchTriangle
  infer_instance

def switchedSupport (N : ℕ) : Finset Triple :=
  let f := Finset.range (2*N)
  (f ×ˢ (f ×ˢ f)).filter fun a =>
    InSwitchTriangle N a.1 a.2.1 a.2.2 ∧ (recoveredPrime a).Prime

private theorem mem_support {N r s t : ℕ} :
    (r,s,t) ∈ switchedSupport N ↔ InSwitchTriangle N r s t ∧ (recoveredPrime (r,s,t)).Prime := by
  constructor
  · exact fun h => (Finset.mem_filter.mp h).2
  · rintro ⟨h,hq⟩
    apply Finset.mem_filter.mpr
    refine ⟨?_,h,hq⟩
    rcases h with ⟨h1,h2,_,hrs,hst,_,_,_,_,hu,_⟩
    have ht : t ≤ r*s*t := Nat.le_mul_of_pos_left _ (Nat.mul_pos h1.pos h2.pos)
    simpa only [Finset.mem_product,Finset.mem_range] using
      (show r < 2*N ∧ s < 2*N ∧ t < 2*N by omega)

private def switchPrimes (N : ℕ) :=
  (roughPrimes N).filter fun q => switched (2*N) (companion q)

private theorem decode {N r s t : ℕ} (h : (r,s,t) ∈ switchedSupport N) :
    recoveredPrime (r,s,t) ∈ switchPrimes N ∧
      (companion (recoveredPrime (r,s,t))).primeFactorsList = [r,s,t] := by
  rcases mem_support.mp h with ⟨⟨h1,h2,h3,hrs,hst,hrough,hr,hs,hl,hu,_,hmod⟩,hq⟩
  let q := recoveredPrime (r,s,t)
  have eqm : companion q = r*s*t := by
    change 2*((r*s*t+1)/2)-1 = r*s*t
    omega
  have hI : N/2 < q ∧ q ≤ N := by change N/2 < (r*s*t+1)/2 ∧ (r*s*t+1)/2 ≤ N; omega
  have hperm : [r,s,t].Perm (companion q).primeFactorsList := by
    apply Nat.primeFactorsList_unique
    · simp [eqm,Nat.mul_assoc]
    · simp [h1,h2,h3]
  have hpair : [r,s,t].Pairwise (· ≤ ·) := by simp [hrs,hst,hrs.trans hst]
  have hf := (hperm.eq_of_pairwise' hpair (Nat.primeFactorsList_sorted (companion q)).pairwise).symm
  refine ⟨Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
    ⟨Finset.mem_Ioc.mpr hI,hq⟩,?_⟩,?_⟩,hf⟩
  · change ((companion q).primeFactorsList.all (fun p => decide (2*N ≤ p^10))) = true
    rw [hf]; simp [hrough,hrough.trans (Nat.pow_le_pow_left hrs _),
      hrough.trans (Nat.pow_le_pow_left (hrs.trans hst) _)]
  · change decide ((companion q).primeFactorsList.length = 3 ∧
      (companion q).primeFactorsList.countP (fun p => decide (2*N ≤ p^3)) = 2) = true
    rw [hf]
    simp [not_le.mpr hr,hs,hs.trans (Nat.pow_le_pow_left hst _)]

private theorem encode {N q : ℕ} (h : q ∈ switchPrimes N) :
    ∃ r s t, (r,s,t) ∈ switchedSupport N ∧ recoveredPrime (r,s,t) = q := by
  obtain ⟨hrough,hswitch⟩ := Finset.mem_filter.mp h
  obtain ⟨hpi,ha⟩ := Finset.mem_filter.mp hrough
  obtain ⟨hI,hq⟩ := Finset.mem_filter.mp hpi
  obtain ⟨hlo,hhi⟩ := Finset.mem_Ioc.mp hI
  have hpq := hq.two_le
  have hm : 0 < companion q := by unfold companion; omega
  change decide ((companion q).primeFactorsList.length = 3 ∧
    (companion q).primeFactorsList.countP (fun p => decide (2*N ≤ p^3)) = 2) = true at hswitch
  obtain ⟨hlen,hcount⟩ := of_decide_eq_true hswitch
  obtain ⟨r,s,t,hf⟩ := List.length_eq_three.mp hlen
  have hpair := (Nat.primeFactorsList_sorted (companion q)).pairwise
  rw [hf] at hpair hcount ha
  simp only [List.pairwise_cons,List.mem_cons,forall_eq_or_imp,
    List.Pairwise.nil,List.not_mem_nil,false_implies,implies_true,and_true] at hpair
  have hrs : r ≤ s := by grind
  have hst : s ≤ t := by grind
  have h1 : Nat.Prime r := Nat.prime_of_mem_primeFactorsList (by rw [hf]; simp)
  have h2 : Nat.Prime s := Nat.prime_of_mem_primeFactorsList (by rw [hf]; simp)
  have h3 : Nat.Prime t := Nat.prime_of_mem_primeFactorsList (by rw [hf]; simp)
  have eqm := Nat.prod_primeFactorsList hm.ne'
  rw [hf] at eqm
  simp only [List.prod_cons,List.prod_nil,Nat.mul_one,← Nat.mul_assoc] at eqm
  have hrec : recoveredPrime (r,s,t) = q := by
    change (r*s*t+1)/2 = q
    unfold companion at eqm; omega
  have hqodd : Odd q := hq.odd_of_ne_two (by
    intro ht
    have h8 : 8 ≤ r*s*t := Nat.mul_le_mul (Nat.mul_le_mul h1.two_le h2.two_le) h3.two_le
    unfold companion at eqm; omega)
  have hres : r*s*t % 4 = 1 := by
    obtain ⟨j,hj⟩ := hqodd
    unfold companion at eqm; omega
  have hr : r^3 < 2*N := by
    by_contra! h
    simp [h,h.trans (Nat.pow_le_pow_left hrs _),
      h.trans (Nat.pow_le_pow_left (hrs.trans hst) _)] at hcount
  have hs : 2*N ≤ s^3 := by
    by_contra! h
    simp [List.countP_cons,not_le.mpr hr,not_le.mpr h] at hcount
    split at hcount <;> omega
  have ht : 2*N ≤ r^10 := by simpa using (List.all_eq_true.mp ha r (by simp))
  have hl : N ≤ r*s*t := by unfold companion at eqm; omega
  have hu : r*s*t < 2*N := by unfold companion at eqm; omega
  have htri : r*s^2 < 2*N := by
    rw [pow_two,←Nat.mul_assoc]
    exact lt_of_le_of_lt (Nat.mul_le_mul_left _ hst) hu
  refine ⟨r,s,t,mem_support.mpr ⟨⟨h1,h2,h3,hrs,hst,ht,hr,hs,hl,hu,htri,hres⟩,?_⟩,hrec⟩
  rwa [hrec]

/-- An exact finite change of variables for the actual switched count. -/
theorem switched_triple_count_eq (N : ℕ) : tripleCount N = (switchedSupport N).card := by
  symm
  change (switchedSupport N).card = (switchPrimes N).card
  apply Finset.card_bij (fun a _ => recoveredPrime a)
  · rintro ⟨r,s,t⟩ h
    exact (decode h).1
  · rintro ⟨r,s,t⟩ h ⟨r',s',t'⟩ h' heq
    have hl := (decode h).2
    rw [heq,(decode h').2] at hl
    simpa using hl.symm
  · intro q hq
    obtain ⟨r,s,t,h,heq⟩ := encode hq
    exact ⟨(r,s,t),h,heq⟩


/-- The three factors are prime, while the affine form is unrestricted. -/
def triprimeTriangle (N : ℕ) : Finset Triple :=
  let f := Finset.range (2*N)
  (f ×ˢ (f ×ˢ f)).filter fun a => InSwitchTriangle N a.1 a.2.1 a.2.2

/-- Count products of the three primes of the triangle in a single residue class. -/
def switchAP (N d : ℕ) : ℕ :=
  ((triprimeTriangle N).filter fun a => tripleProduct a % (4*d) = 2*d-1).card

theorem switch_modulus {m d : ℕ} (hm : m%4 = 1) (hd : 0 < d) :
    d ∣ (m+1)/2 ↔ m%(4*d) = 2*d-1 := by
  have he : m+1 = 2*((m+1)/2) := by omega
  constructor
  · rintro ⟨k,hk⟩
    have ho : Odd ((m+1)/2) := Nat.odd_iff.mpr (by omega)
    rw [hk] at ho
    obtain ⟨j,hj⟩ := (Nat.odd_mul.mp ho).2
    have ht : m+1 = 4*d*j+2*d := by rw [he,hk,hj]; ring
    have hform : m = (2*d-1)+(4*d)*j := by omega
    rw [hform,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt (by omega)]
  · intro hc
    have hdiv := Nat.mod_add_div m (4*d)
    rw [hc] at hdiv
    have ht : m+1 = (4*d)*(m/(4*d))+2*d := by omega
    have hr : m+1 = 2*(d*(2*(m/(4*d))+1)) := by rw [ht]; ring
    exact ⟨2*(m/(4*d))+1, by omega⟩

private theorem triangle_properties {N : ℕ} {a : Triple} (h : a ∈ triprimeTriangle N) :
    N ≤ tripleProduct a ∧ tripleProduct a % 4 = 1 := by
  have hr := (Finset.mem_filter.mp h).2
  rcases hr with ⟨_,_,_,_,_,_,_,_,hl,_,_,hp⟩
  exact ⟨hl,hp⟩

private theorem ap_dvd (N d : ℕ) (hd : 0 < d) :
    switchAP N d = ((triprimeTriangle N).filter fun a => d ∣ recoveredPrime a).card := by
  unfold switchAP
  congr 1
  apply Finset.filter_congr
  intro a ha
  exact (switch_modulus (triangle_properties ha).2 hd).symm

private def divisorWeight (a : Triple) (d : ℕ) (w : ℕ → ℝ) : ℝ :=
  if d ∣ recoveredPrime a then w d else 0

private theorem divisor_square_expansion (N : ℕ) (D : Finset ℕ) (w : ℕ → ℝ)
    (hd : ∀ d ∈ D, 0 < d) :
    (∑ a ∈ triprimeTriangle N, (∑ d ∈ D, divisorWeight a d w)^2) =
      ∑ d ∈ D, ∑ e ∈ D, w d*w e*(switchAP N (Nat.lcm d e) : ℝ) := by
  calc
    _ = ∑ a ∈ triprimeTriangle N, ∑ d ∈ D, ∑ e ∈ D, divisorWeight a d w*divisorWeight a e w := by
      simp only [pow_two,Finset.sum_mul,Finset.mul_sum]
      exact Finset.sum_congr rfl (fun a _ => Finset.sum_comm)
    _ = ∑ d ∈ D, ∑ e ∈ D, ∑ a ∈ triprimeTriangle N, divisorWeight a d w*divisorWeight a e w := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro d _
      rw [Finset.sum_comm]
    _ = _ := by
      apply Finset.sum_congr rfl
      intro d dD
      apply Finset.sum_congr rfl
      intro e eD
      have ht := ap_dvd N (Nat.lcm d e) (Nat.lcm_pos (hd d dD) (hd e eD))
      rw [ht,Finset.natCast_card_filter,Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro a _
      by_cases h1 : d ∣ recoveredPrime a <;> by_cases h2 : e ∣ recoveredPrime a <;>
        simp [divisorWeight,Nat.lcm_dvd_iff,h1,h2]

/-- Finite switched Selberg upper bound with arbitrary real sieve coefficients.
The right side only counts triprime products in explicit residue classes; it imposes
no primality condition on the affine companion. -/
theorem switched_selberg_upper (N : ℕ) (D : Finset ℕ) (w : ℕ → ℝ)
    (h1 : 1 ∈ D) (hw : w 1 = 1) (hD : ∀ d ∈ D, 0 < d ∧ d ≤ N/2) :
    (tripleCount N : ℝ) ≤
      ∑ d ∈ D, ∑ e ∈ D, w d*w e*(switchAP N (Nat.lcm d e) : ℝ) := by
  rw [← divisor_square_expansion N D w (fun d hd => (hD d hd).1),switched_triple_count_eq]
  have hs : switchedSupport N = (triprimeTriangle N).filter (fun a => (recoveredPrime a).Prime) := by
    ext a
    simp only [switchedSupport,triprimeTriangle,Finset.mem_filter]
    tauto
  rw [hs,Finset.natCast_card_filter]
  apply Finset.sum_le_sum
  intro a ha
  by_cases hq : (recoveredPrime a).Prime
  · rw [if_pos hq]
    have hqN : N/2 < recoveredPrime a := by
      have h := triangle_properties ha
      unfold recoveredPrime; omega
    have he : ∑ d ∈ D, divisorWeight a d w = w 1 := by
      rw [Finset.sum_eq_single_of_mem 1 h1]
      · simp [divisorWeight]
      · intro d hd h
        have hnd : ¬d ∣ recoveredPrime a := by
          intro hdv
          rcases hq.eq_one_or_self_of_dvd d hdv with h'|h'
          · exact h h'
          · have := (hD d hd).2; omega
        simp [divisorWeight,hnd]
    rw [he,hw]; norm_num
  · simp [hq,sq_nonneg]


private theorem target_coprime {d : ℕ} (hd : 0 < d) : (2*d-1).Coprime (4*d) := by
  have h1 : (2*d-1).Coprime (2*d) := by
    nth_rw 2 [show 2*d = (2*d-1)+1 by omega]
    exact Nat.coprime_self_add_right.mpr (by simp)
  have h2 : (2*d-1).Coprime 2 := Nat.coprime_two_right.mpr (Nat.odd_iff.mpr (by omega))
  rw [show 4*d = 2*(2*d) by ring]
  exact h2.mul_right h1

/-- In one row M=rs, if M is coprime to 4d the affine test singles out one
reduced residue class for the remaining prime t. -/
theorem switch_row_class {M d : ℕ} (hd : 0 < d) (hM : M.Coprime (4*d)) :
    ∃ a < 4*d, a.Coprime (4*d) ∧ ∀ n : ℕ,
      (M*n)%(4*d) = 2*d-1 ↔ n%(4*d) = a := by
  obtain ⟨a,ha,hm⟩ := Nat.exists_mul_mod_eq_of_coprime (2*d-1) hM (by omega)
  have hm' : M*a%(4*d) = 2*d-1 := hm.trans (Nat.mod_eq_of_lt (by omega))
  have hcop : (M*a).Coprime (4*d) := by
    change Nat.gcd (M*a) (4*d) = 1
    rw [Nat.gcd_comm,Nat.gcd_rec,hm']
    exact (target_coprime hd).gcd_eq_one
  refine ⟨a,ha,(Nat.coprime_mul_iff_left.mp hcop).2,?_⟩
  intro n
  constructor
  · intro h
    have hh : Nat.ModEq (4*d) (M*n) (M*a) := h.trans hm'.symm
    exact Eq.trans (Nat.ModEq.cancel_left_of_coprime hM.symm.gcd_eq_one hh) (Nat.mod_eq_of_lt ha)
  · intro h
    have hn : Nat.ModEq (4*d) n a := h.trans (Nat.mod_eq_of_lt ha).symm
    exact Eq.trans (hn.mul_left M) hm'

/-- Log-weighted third primes in the affine row M=rs at a cumulative endpoint. -/
noncomputable def switchRowWeight (x : ℝ) (M b : ℕ) : ℝ :=
  ∑ t ∈ ((Finset.Icc 0 ⌊x⌋₊).filter Nat.Prime).filter
    (fun t => (M*t)%b = 2*(b/4)-1), Real.log t

private theorem row_residues (M : ℕ) :
    ∃ f : ℕ → ℕ, (∀ b : ℕ, 1 ≤ b → f b < b ∧ (f b).Coprime b) ∧
      ∀ b : ℕ, 1 ≤ b → 4 ∣ b → M.Coprime b → ∀ n : ℕ,
        (M*n)%b = 2*(b/4)-1 ↔ n%b = f b := by
  classical
  have ex (b : ℕ) : ∃ a : ℕ, (1 ≤ b → a < b ∧ a.Coprime b) ∧
      (1 ≤ b → 4 ∣ b → M.Coprime b → ∀ n : ℕ, (M*n)%b = 2*(b/4)-1 ↔ n%b = a) := by
    by_cases h : 1 ≤ b ∧ 4 ∣ b ∧ M.Coprime b
    · obtain ⟨hb,⟨d,rfl⟩,hm⟩ := h
      obtain ⟨a,ha,hc,hp⟩ := switch_row_class (show 0 < d by omega) hm
      exact ⟨a,fun _ => ⟨ha,hc⟩,fun _ _ _ n => by simpa using hp n⟩
    · refine ⟨1%b,fun hb => ⟨Nat.mod_lt _ hb,?_⟩,?_⟩
      · change Nat.gcd (1%b) b = 1
        rw [← Nat.gcd_rec b 1]; simp
      · exact fun h1 h2 h3 => False.elim (h ⟨h1,h2,h3⟩)
  choose f hf using ex
  exact ⟨f,fun b => (hf b).1,fun b => (hf b).2⟩

open Filter in
/-- Unconditional Bombieri--Vinogradov on every individual switched row.
The constants and threshold are uniform in M; the level is relative to the
third-prime endpoint x. -/
theorem switched_row_bombieri_vinogradov {β : ℝ} (hβ : 0 < β) (hhalf : β < 1/2)
    (A : ℕ) (hA : 0 < A) : ∃ C : ℝ, 0 < C ∧ ∀ᶠ x : ℝ in atTop, ∀ M : ℕ,
      (∑ b ∈ (Finset.Icc 1 ⌊x^β⌋₊).filter (fun b => 4 ∣ b ∧ M.Coprime b),
        |switchRowWeight x M b - x/b.totient|) ≤ C*x/(Real.log x)^A := by
  obtain ⟨C,hC,h⟩ := Erdos287PrimeTheory.prime_distribution_half β hβ hhalf A hA
  refine ⟨C,hC,?_⟩
  filter_upwards [h] with x hx
  intro M
  obtain ⟨f,hf,hm⟩ := row_residues M
  have he {b : ℕ} (hb : 1 ≤ b) (hd : 4 ∣ b) (hc : M.Coprime b) :
      switchRowWeight x M b = Erdos287MajorArcs.primeWeight x b (f b) := by
    unfold switchRowWeight Erdos287MajorArcs.primeWeight
    apply Finset.sum_congr _ (fun _ _ => rfl)
    exact Finset.filter_congr (fun n _ => hm b hb hd hc n)
  calc
    _ = ∑ b ∈ (Finset.Icc 1 ⌊x^β⌋₊).filter (fun b => 4 ∣ b ∧ M.Coprime b),
        |Erdos287MajorArcs.primeWeight x b (f b)-x/b.totient| := by
      apply Finset.sum_congr rfl
      intro b hb
      obtain ⟨hb',hd,hc⟩ := Finset.mem_filter.mp hb
      rw [he (Finset.mem_Icc.mp hb').1 hd hc]
    _ ≤ ∑ b ∈ Finset.Icc 1 ⌊x^β⌋₊, |Erdos287MajorArcs.primeWeight x b (f b)-x/b.totient| :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun _ _ _ => abs_nonneg _)
    _ ≤ _ := hx f hf


/-- Exact membership in a progression of a fixed (r,s) row. For odd d, its
affine residue automatically imposes the required class modulo four. -/
theorem switch_row_support {N r s t d : ℕ} (hd : Odd d)
    (h1 : r.Prime) (h2 : s.Prime) (hrs : r ≤ s)
    (hz : 2*N ≤ r^10) (hr : r^3 < 2*N) (hs : 2*N ≤ s^3) :
    ((r,s,t) ∈ triprimeTriangle N ∧ (r*s*t)%(4*d) = 2*d-1) ↔
      t.Prime ∧ s ≤ t ∧ N ≤ r*s*t ∧ r*s*t < 2*N ∧ (r*s*t)%(4*d) = 2*d-1 := by
  constructor
  · rintro ⟨ha,h⟩
    have hp := (Finset.mem_filter.mp ha).2
    rcases hp with ⟨_,_,ht,_,hst,_,_,_,hl,hu,_⟩
    exact ⟨ht,hst,hl,hu,h⟩
  · rintro ⟨hp,hst,hl,hu,hm⟩
    have hdt : 0 < d := by obtain ⟨k,hk⟩ := hd; omega
    have h4 : r*s*t%4 = 1 := by
      have H := congrArg (fun j => j%4) hm
      rw [Nat.mod_mod_of_dvd _ (dvd_mul_right 4 d)] at H
      have hdo := Nat.odd_iff.mp hd
      omega
    have htri : r*s^2 < 2*N := by
      rw [pow_two,←Nat.mul_assoc]
      exact lt_of_le_of_lt (Nat.mul_le_mul_left _ hst) hu
    have hb : t ≤ r*s*t := Nat.le_mul_of_pos_left _ (Nat.mul_pos h1.pos h2.pos)
    refine ⟨Finset.mem_filter.mpr ⟨?_,h1,h2,hp,hrs,hst,hz,hr,hs,hl,hu,htri,h4⟩,hm⟩
    simpa only [Finset.mem_product,Finset.mem_range] using
      (show r < 2*N ∧ s < 2*N ∧ t < 2*N by omega)


open Filter in
/-- Interval Bombieri--Vinogradov for a finite family of switched rows.
The common level is measured at the shortest endpoint y. The sum of the row
errors is absolute; no cancellation between different pairs is assumed. -/
theorem switched_rows_interval_bv {β : ℝ} (hβ : 0 < β) (hhalf : β < 1/2)
    (A : ℕ) (hA : 0 < A) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ y : ℝ in atTop,
      ∀ (R : Finset (ℕ × ℕ)) (L U : ℕ × ℕ → ℝ),
        (∀ v ∈ R, y ≤ L v ∧ L v ≤ U v) →
        (∑ v ∈ R, ∑ b ∈ (Finset.Icc 1 ⌊y^β⌋₊).filter (fun b => 4 ∣ b ∧ (v.1*v.2).Coprime b),
          |(switchRowWeight (U v) (v.1*v.2) b - switchRowWeight (L v) (v.1*v.2) b) -
            (U v-L v)/b.totient|) ≤
          ∑ v ∈ R, (C*U v/(Real.log (U v))^A + C*L v/(Real.log (L v))^A) := by
  obtain ⟨C,hC,h⟩ := switched_row_bombieri_vinogradov hβ hhalf A hA
  obtain ⟨y₀,hy⟩ := eventually_atTop.1 h
  refine ⟨C,hC,?_⟩
  filter_upwards [eventually_ge_atTop y₀,eventually_ge_atTop (1 : ℝ)] with y hy₀ hy1
  intro R L U hLU
  apply Finset.sum_le_sum
  intro v hv
  let M := v.1*v.2
  let mods := fun (x : ℝ) => (Finset.Icc 1 ⌊x^β⌋₊).filter (fun b => 4 ∣ b ∧ M.Coprime b)
  let err := fun (x : ℝ) (b : ℕ) => switchRowWeight x M b - x/b.totient
  have hyx {x : ℝ} (hx : y ≤ x) : mods y ⊆ mods x := by
    apply Finset.filter_subset_filter
    exact Finset.Icc_subset_Icc le_rfl (Nat.floor_mono (Real.rpow_le_rpow (by linarith) hx hβ.le))
  have hend {x : ℝ} (hx : y ≤ x) :
      (∑ b ∈ mods y, |err x b|) ≤ C*x/(Real.log x)^A :=
    (Finset.sum_le_sum_of_subset_of_nonneg (hyx hx) (fun b _ _ => abs_nonneg (err x b))).trans
      (hy x (hy₀.trans hx) M)
  have hL := (hLU v hv).1
  have hU := hL.trans (hLU v hv).2
  calc
    _ ≤ ∑ b ∈ mods y, (|err (U v) b|+|err (L v) b|) := by
      apply Finset.sum_le_sum
      intro b _
      have he : switchRowWeight (U v) M b-switchRowWeight (L v) M b-(U v-L v)/b.totient =
          err (U v) b - err (L v) b := by dsimp [err]; ring
      rw [show v.1*v.2 = M from rfl,he]
      exact abs_sub _ _
    _ ≤ _ := by rw [Finset.sum_add_distrib]; exact add_le_add (hend hU) (hend hL)


def rowLower (N r s : ℕ) : ℕ := max (s-1) ((N-1)/(r*s))
def rowUpper (N r s : ℕ) : ℕ := (2*N-1)/(r*s)

/-- Endpoints for the actual third-prime interval, inclusive on the right. -/
theorem switch_row_endpoints {N r s t d : ℕ} (hd : Odd d)
    (h1 : r.Prime) (h2 : s.Prime) (hrs : r ≤ s)
    (hz : 2*N ≤ r^10) (hr : r^3 < 2*N) (hs : 2*N ≤ s^3) :
    ((r,s,t) ∈ triprimeTriangle N ∧ (r*s*t)%(4*d) = 2*d-1) ↔
      t.Prime ∧ t ∈ Finset.Ioc (rowLower N r s) (rowUpper N r s) ∧
        (r*s*t)%(4*d) = 2*d-1 := by
  rw [switch_row_support hd h1 h2 hrs hz hr hs]
  have hm := Nat.mul_pos h1.pos h2.pos
  have hp := h2.pos
  have hN : 0 < N := by omega
  simp only [rowLower,rowUpper,Finset.mem_Ioc,max_lt_iff,Nat.div_lt_iff_lt_mul hm,
    Nat.le_div_iff_mul_le hm,Nat.mul_comm t (r*s)]
  rw [show s-1 < t ↔ s ≤ t by omega,
    show N-1 < r*s*t ↔ N ≤ r*s*t by omega,
    show r*s*t ≤ 2*N-1 ↔ r*s*t < 2*N by omega]
  tauto

/-- Every nonempty row reaches a third-prime endpoint on scale at least X^(1/3)/2. -/
theorem row_endpoint_lower {N r s : ℕ} (hp : s.Prime) (hs : 2*N ≤ s^3) :
    (2*(N : ℝ))^(1/3 : ℝ)/2 ≤ rowLower N r s := by
  have hc : (2*(N : ℝ))^(1/3 : ℝ) ≤ s := by
    rw [one_div]
    apply (Real.rpow_inv_le_iff_of_pos (by positivity) (Nat.cast_nonneg s)
      (by norm_num : (0 : ℝ) < 3)).mpr
    rw [show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num,Real.rpow_natCast]
    exact_mod_cast hs
  have hh : s ≤ 2 * rowLower N r s := by
    have hs2 := hp.two_le
    have hle := le_max_left (s-1) ((N-1)/(r*s))
    unfold rowLower
    omega
  have hhr : (s : ℝ) ≤ 2*(rowLower N r s : ℝ) := by exact_mod_cast hh
  linarith


/-- Squaring the harmonic sum bounds the total row lengths after division by rs. -/
private theorem reciprocal_rows (X : ℕ) (R : Finset (ℕ × ℕ))
    (hR : R ⊆ Finset.Icc 1 X ×ˢ Finset.Icc 1 X) :
    (∑ v ∈ R, (v.1 : ℝ)⁻¹*(v.2 : ℝ)⁻¹) ≤ (1+Real.log X)^2 := by
  have h := harmonic_le_one_add_log X
  have h0 : 0 ≤ (harmonic X : ℝ) := by
    rw [harmonic_eq_sum_Icc,Rat.cast_sum]
    exact Finset.sum_nonneg fun i _ => by simp only [Rat.cast_inv,Rat.cast_natCast]; positivity
  calc
    _ ≤ ∑ v ∈ Finset.Icc 1 X ×ˢ Finset.Icc 1 X, (v.1 : ℝ)⁻¹*(v.2 : ℝ)⁻¹ :=
      Finset.sum_le_sum_of_subset_of_nonneg hR (fun _ _ _ => by positivity)
    _ = (harmonic X : ℝ)^2 := by
      rw [Finset.sum_product,harmonic_eq_sum_Icc,pow_two,Rat.cast_sum,Finset.sum_mul_sum]
      simp only [Rat.cast_inv,Rat.cast_natCast]
    _ ≤ _ := by gcongr

open Filter in
/-- After the rows are summed, the explicit common-level bound has only a squared
harmonic loss. One may insert y=X^(1/3)/2 by the preceding endpoint lemma. -/
theorem switched_rows_common_level {β : ℝ} (hβ : 0 < β) (hhalf : β < 1/2)
    (A : ℕ) (hA : 0 < A) : ∃ C : ℝ, 0 < C ∧ ∀ᶠ y : ℝ in atTop,
      ∀ (N : ℕ) (R : Finset (ℕ × ℕ)), R ⊆ Finset.Icc 1 (2*N) ×ˢ Finset.Icc 1 (2*N) →
      (∀ v ∈ R, y ≤ rowLower N v.1 v.2 ∧ rowLower N v.1 v.2 ≤ rowUpper N v.1 v.2) →
      (∑ v ∈ R, ∑ b ∈ (Finset.Icc 1 ⌊y^β⌋₊).filter (fun b => 4 ∣ b ∧ (v.1*v.2).Coprime b),
        |(switchRowWeight (rowUpper N v.1 v.2) (v.1*v.2) b -
          switchRowWeight (rowLower N v.1 v.2) (v.1*v.2) b) -
          ((rowUpper N v.1 v.2 : ℝ)-(rowLower N v.1 v.2 : ℝ))/b.totient|) ≤
        (2*C*(2*N)/(Real.log y)^A)*(1+Real.log (2*N))^2 := by
  obtain ⟨C,hC,h⟩ := switched_rows_interval_bv hβ hhalf A hA
  refine ⟨C,hC,?_⟩
  filter_upwards [h,eventually_gt_atTop (1 : ℝ)] with y hy hy1
  intro N R hR hr
  let L := fun v : ℕ × ℕ => (rowLower N v.1 v.2 : ℝ)
  let U := fun v : ℕ × ℕ => (rowUpper N v.1 v.2 : ℝ)
  have hLU (v) (hv : v ∈ R) : y ≤ L v ∧ L v ≤ U v :=
    ⟨(hr v hv).1,by dsimp [L,U]; exact_mod_cast (hr v hv).2⟩
  have hY := Real.log_pos hy1
  let K : ℝ := 2*C*(2*N)/(Real.log y)^A
  refine (hy R L U hLU).trans ?_
  calc
    _ ≤ ∑ v ∈ R, K*((v.1 : ℝ)⁻¹*(v.2 : ℝ)⁻¹) := by
      apply Finset.sum_le_sum
      intro v hv
      have hr1 := (Finset.mem_Icc.mp (Finset.mem_product.mp (hR hv)).1).1
      have hr2 := (Finset.mem_Icc.mp (Finset.mem_product.mp (hR hv)).2).1
      have hpos1 : 0 < (v.1 : ℝ) := by exact_mod_cast hr1
      have hpos2 : 0 < (v.2 : ℝ) := by exact_mod_cast hr2
      have hU : U v ≤ (2*N : ℝ)/((v.1 : ℝ)*v.2) := by
        dsimp [U,rowUpper]
        calc
          _ ≤ ((2*N-1 : ℕ) : ℝ)/((v.1*v.2 : ℕ) : ℝ) := Nat.cast_div_le
          _ ≤ _ := by push_cast; gcongr; exact_mod_cast Nat.sub_le (2*N) 1
      have endpoint (z : ℝ) (hl : y ≤ z) (hu : z ≤ U v) :
          C*z/(Real.log z)^A ≤ C*((2*N : ℝ)/((v.1 : ℝ)*v.2))/(Real.log y)^A := by
        have hz : 0 < z := by linarith
        have hlog : Real.log y ≤ Real.log z := Real.log_le_log (by linarith) hl
        apply div_le_div₀
        · positivity
        · exact mul_le_mul_of_nonneg_left (hu.trans hU) hC.le
        · positivity
        · exact pow_le_pow_left₀ hY.le hlog _
      have hv' := hLU v hv
      apply (add_le_add (endpoint (U v) (hv'.1.trans hv'.2) le_rfl)
        (endpoint (L v) hv'.1 hv'.2)).trans_eq
      dsimp [K]
      ring
    _ = K*(∑ v ∈ R, (v.1 : ℝ)⁻¹*(v.2 : ℝ)⁻¹) := (Finset.mul_sum ..).symm
    _ ≤ _ := by
      have hK : 0 ≤ K := by dsimp [K]; positivity
      have hh := mul_le_mul_of_nonneg_left (reciprocal_rows (2*N) R hR) hK
      simpa [K] using hh

end Erdos287PrimeTheory.Chen
