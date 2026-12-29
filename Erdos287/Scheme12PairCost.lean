import Erdos287.Scheme12Fibers
import Erdos287.Scheme12AuxRows

/-! Endpoint Bombieri--Vinogradov for the entire auxiliary square, retaining
the two endpoint errors and a common constant independent of the cutoffs. -/
namespace Erdos287.Scheme12PairCost
open Finset Real Erdos287GapTheory ElliottHalberstamConjecture
open Erdos287GapTheory.AffineSieve LocalModel Scheme11Grouped Scheme12Fibers Scheme12AuxRows
open Scheme11SelbergAux (coeff coeff_bound)
open scoped Classical
noncomputable section

variable {P T u r : ℕ} {R : ℝ}

theorem coeff_support (h : coeff P R r ≠ 0) : Squarefree r ∧ r.Coprime P := by
  have hn : ((sieveAtoms P R).filter (r ∣ ·)).Nonempty := by
    by_contra h0
    rw [not_nonempty_iff_eq_empty] at h0
    exact h (by simp [Scheme11SelbergAux.coeff,h0])
  obtain ⟨s,hs⟩ := hn
  obtain ⟨hs,hd⟩ := mem_filter.mp hs
  obtain ⟨_,sf,co⟩ := mem_filter.mp hs
  exact ⟨sf.squarefree_of_dvd hd,co.symm.of_dvd_left hd⟩

theorem lcm_support (hr : coeff P R r ≠ 0) (hu : coeff P R u ≠ 0) :
    Squarefree (Nat.lcm r u) ∧ (Nat.lcm r u).Coprime P := by
  obtain ⟨sr,cr⟩ := coeff_support hr
  obtain ⟨su,cu⟩ := coeff_support hu
  let Q := r.primeFactors ∪ u.primeFactors
  have pr (p : ℕ) (hp : p ∈ Q) : p.Prime := by
    rcases mem_union.mp hp with h|h <;> exact (Nat.mem_primeFactors.mp h).1
  let M := ∏ p∈Q,p
  have hM : Squarefree M := by
    apply Finset.squarefree_prod_of_pairwise_isCoprime
    · intro p hp q hq hn
      exact Nat.coprime_iff_isRelPrime.mp ((Nat.coprime_primes (pr p hp) (pr q hq)).mpr hn)
    · exact fun p hp => (pr p hp).squarefree
  have dv (n : ℕ) (hn : Squarefree n) (h : n.primeFactors ⊆ Q) : n ∣ M := by
    simpa only [id_eq,Nat.prod_primeFactors_of_squarefree hn,M] using prod_dvd_prod_of_subset _ _ id h
  exact ⟨hM.squarefree_of_dvd (Nat.lcm_dvd (dv r sr subset_union_left) (dv u su subset_union_right)),
    (cr.mul_left cu).of_dvd_left (Nat.lcm_dvd_mul r u)⟩

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {i j : ι} {d e : ι → ℕ}

theorem active_of_allowed (hd : d ∈ marked T P i j) (he : e ∈ marked T P i j)
    (hr : coeff P R r ≠ 0) (hu : coeff P R u ≠ 0) (ok : allowed d e P (Nat.lcm r u)) :
    Active i j T P (d,e,r,u) := by
  have sf := (modulus_specs (v:=(d,e)) (mem_filter.mp hd).1 (mem_filter.mp he).1 ok.1).1
  exact ⟨hd,he,ok,(Nat.squarefree_mul ok.2.2.symm).mpr ⟨sf,(lcm_support hr hu).1⟩⟩

def terms (i j : ι) (T P : ℕ) (R : ℝ) : Finset (Quad ι) :=
  (marked T P i j ×ˢ marked T P i j ×ˢ Icc 1 ⌊R⌋₊ ×ˢ Icc 1 ⌊R⌋₊).filter
    (fun v => coeff P R v.2.2.1 ≠ 0 ∧ coeff P R v.2.2.2 ≠ 0 ∧
      allowed v.1 v.2.1 P (Nat.lcm v.2.2.1 v.2.2.2))

def amp (l : (ι → ℕ) → ℝ) (P : ℕ) (R : ℝ) (v : Quad ι) : ℝ :=
  |l v.1 * l v.2.1 * (coeff P R v.2.2.1 * coeff P R v.2.2.2)|

theorem term_info {v : Quad ι} (hv : v ∈ terms i j T P R) :
    Active i j T P v ∧ qpart v ≤ T^2 * ⌊R⌋₊^2 := by
  rcases v with ⟨d,e,r,u⟩
  simp only [terms,mem_filter,mem_product,mem_Icc] at hv
  obtain ⟨⟨hd,he,⟨rp,rb⟩,up,ub⟩,hr,hu,ok⟩ := hv
  refine ⟨active_of_allowed hd he hr hu ok,Nat.mul_le_mul ?_ ?_⟩
  · exact (modulus_specs (v:=(d,e)) (mem_filter.mp hd).1 (mem_filter.mp he).1 ok.1).2.1
  · rw [sq]
    exact (Nat.lcm_le_mul rp up).trans (Nat.mul_le_mul rb ub)

theorem split_cost (l : (ι → ℕ) → ℝ) (i j : ι) (T P : ℕ) (R : ℝ) (a L U : ℕ) :
    totalCost l i j P T R a L U =
      (∑ v ∈ terms i j T P R, amp l P R v * E (a*U+1) (a*P*qpart v)) +
      (∑ v ∈ terms i j T P R, amp l P R v * E (a*L) (a*P*qpart v)) := by
  rw [← sum_add_distrib,terms,sum_filter]
  simp only [sum_product,totalCost,amp,qpart,cost,modulus,Nat.mul_assoc]
  refine sum_congr rfl fun d _ => sum_congr rfl fun e _ =>
    sum_congr rfl fun r _ => sum_congr rfl fun u _ => ?_
  by_cases hr : coeff P R r = 0
  · simp [hr]
  by_cases hu : coeff P R u = 0
  · simp [hu]
  by_cases h : allowed d e P (Nat.lcm r u) <;> simp [hr,hu,h,mul_add]


def Endpoint (θ : ℝ) (a P T : ℕ) (R : ℝ) (x : ℕ) : Prop :=
  2 < x ∧ 2 ≤ log x ∧ a*P*(T^2*⌊R⌋₊^2) ≤ ⌊(x:ℝ)^θ⌋₊

set_option maxHeartbeats 800000 in
theorem totalCost_log_saving {θ : ℝ} (hθ : θ < 1/2) (k : ℕ) :
    ∃ c > (0:ℝ), ∀ {T P : ℕ} {i j : ι} {a L U : ℕ} {R B : ℝ} (l : (ι → ℕ) → ℝ),
      0 < a*P → 1 ≤ R → 0 ≤ B → (∀ d∈marked T P i j, |l d| ≤ B) →
      Endpoint θ a P T R (a*U+1) → Endpoint θ a P T R (a*L) →
      totalCost l i j P T R a L U ≤ B^2*c*
        (((a*U+1:ℕ):ℝ)/(log (a*U+1:ℕ))^k + ((a*L:ℕ):ℝ)/(log (a*L:ℕ))^k) := by
  obtain ⟨c,hc,bv⟩ := auxiliary_bv (ι:=ι) hθ k
  refine ⟨c,hc,?_⟩
  intro T P i j a L U R B l hp hR hB hl hu hd
  have one (x : ℕ) (hx : Endpoint θ a P T R x) :
      (∑ v ∈ terms i j T P R, amp l P R v * E x (a*P*qpart v)) ≤ B^2*(c*(x/(log x)^k)) := by
    obtain ⟨h2,hlog,hx⟩ := hx
    have below (v) (hv : v ∈ terms i j T P R) :
        a*P*qpart v ∈ Icc 1 ⌊(x:ℝ)^θ⌋₊ ∧ a*P*qpart v ≤ x := by
      have h := term_info hv
      have ht := (Nat.mul_le_mul_left _ h.2).trans hx
      refine ⟨mem_Icc.mpr ⟨Nat.mul_pos hp (Nat.pos_of_ne_zero h.1.2.2.2.ne_zero),ht⟩,ht.trans ?_⟩
      have xp : 1 ≤ (x:ℝ) := by exact_mod_cast (show 1 ≤ x by omega)
      have hr : (x:ℝ)^θ ≤ x := (Real.rpow_le_rpow_of_exponent_le xp (show θ ≤ 1 by linarith)).trans_eq
        (Real.rpow_one _)
      simpa using Nat.floor_mono hr
    apply (le_abs_self _).trans
    apply bv (i:=i) (j:=j) (T:=T) (P:=P) x (a*P) h2 hlog hp _ _ _ (sq_nonneg B)
      (fun _ hv => (term_info hv).1) below
    intro v hv
    have info := (term_info hv).1
    have ne := count_error_minorant (x:=x) (mem_Icc.mp (below v hv).1).1
    rw [abs_mul,abs_of_nonneg ne]
    apply mul_le_mul_of_nonneg_right _ ne
    rw [amp,abs_abs,abs_mul,abs_mul,abs_mul,pow_two]
    exact (mul_le_of_le_one_right (by positivity)
      (mul_le_one₀ (coeff_bound P hR _) (abs_nonneg _) (coeff_bound P hR _))).trans
      (mul_le_mul (hl _ info.1) (hl _ info.2.1) (abs_nonneg _) hB)
  rw [split_cost]
  exact (add_le_add (one _ hu) (one _ hd)).trans_eq (by ring)


/-- The concrete Selberg coefficients are allowed. The signed principal
form remains inside the bound, with no positivity assumption on its rows. -/
theorem pair_log_saving {θ : ℝ} (hθ : θ < 1/2) (k : ℕ) :
    ∃ c > (0:ℝ), ∀ {T P : ℕ} {i j : ι} {L U : ℕ} {R B : ℝ} {A : ι → ℕ}
      (y : (ι → ℕ) → ℝ), System A P → i ≠ j → T ≤ L → 1 ≤ R → ⌊R⌋₊ ≤ L → L ≤ U →
      0 ≤ B → (∀ d∈support T P, |y d| ≤ B) →
      Endpoint θ (A i) P T R (A i*U+1) → Endpoint θ (A i) P T R (A i*L) →
      let l := coefficients T P y
      let B' := B*((1+log T)^2)^Fintype.card ι * (sieveMass P T)^Fintype.card ι
      let x := A i*U+1
      let z := A i*L
      (∑ n ∈ Icc L U, presieve P n * weight A (support T P) l n *
        prime (form A i n) * prime (form A j n)) ≤
        mainFactor (A i) P L U * mainForm l i j P T R +
          B'^2*c*((x:ℝ)/(log x)^k + (z:ℝ)/(log z)^k) := by
  obtain ⟨c,hc,h⟩ := totalCost_log_saving (ι:=ι) hθ k
  refine ⟨c,hc,?_⟩
  intro T P i j L U R B A y s ne hT hr hL hLU hb hy hu hd l B' x z
  have mass : 0 ≤ sieveMass P T := sum_nonneg (fun _ _ => by positivity)
  have pos : 0 ≤ B' := by dsimp only [B']; positivity
  refine (pair_bound s l ne hT hr hL hLU).trans (add_le_add le_rfl ?_)
  exact h l (Nat.mul_pos (s.slope i) s.pos) hr pos
    (fun d hmem => coefficient_bound hb hy (mem_filter.mp hmem).1) hu hd

end
end Erdos287.Scheme12PairCost
