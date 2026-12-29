import Erdos287PrimeTheory.Pure47Kernel
import Erdos287PrimeTheory.Pure47Rows

/-! The reciprocal-prime mass of the sorted triangular rows, including the diagonal. -/
open Filter Finset Real Set
open scoped Classical Topology Interval
namespace Erdos287PrimeTheory.Pure47
noncomputable section

theorem rpow_exponent {X t : ℝ} (hX : 1<X) (ht : 0<t) : X^(exponent X t) = t := by
  rw [rpow_def_of_pos (by linarith : 0<X),exponent,
    show log X*(log t/log X) = log t by field_simp [(log_pos hX).ne'],exp_log ht]

theorem exponent_mem {X a b : ℝ} (hX : 1<X) {p : ℕ} (hp : p∈primesBetween X a b) :
    exponent X p ∈ Set.Icc a b := by
  have ⟨h,k,p'⟩ := (mem_primesBetween (by linarith : 0<X)).mp hp
  have x := exponent_mono hX (rpow_pos_of_pos (by linarith) _) h.le
  have y := exponent_mono hX (by exact_mod_cast p'.pos : 0<(p:ℝ)) k
  rw [exponent_rpow hX] at x y
  exact ⟨x,y⟩

theorem row_exponents {N p q : ℕ} (hX : 1<2*(N:ℝ)) (hpq : (p,q)∈rows N) :
    let X := 2*(N:ℝ)
    let u := exponent X p
    let v := exponent X q
    3/11 < u ∧ u ≤ 1/3 ∧ u ≤ v ∧ v ≤ (1-u)/2 := by
  dsimp only
  let X := 2*(N:ℝ)
  have ⟨_,_,p',_,q',_,hp,hpq,hsize⟩ := mem_rows.mp hpq
  have xp : 0<(p:ℝ) := by exact_mod_cast p'.pos
  have xq : 0<(q:ℝ) := by exact_mod_cast q'.pos
  have L : 0<log X := log_pos hX
  have lp := log_lt_log (rpow_pos_of_pos (by linarith : 0<X) _) hp
  rw [log_rpow (by linarith : 0<X)] at lp
  have lt : (p:ℝ)*q^2 < X := by dsimp [X]; exact_mod_cast hsize
  have hlt := log_lt_log (mul_pos xp (pow_pos xq 2)) lt
  rw [log_mul xp.ne' (pow_pos xq _).ne',log_pow] at hlt
  norm_num only [Nat.cast_ofNat] at hlt
  have le := log_le_log xp (by exact_mod_cast hpq : (p:ℝ)≤q)
  change 3/11 < log p/log X ∧ log p/log X ≤ 1/3 ∧
    log p/log X ≤ log q/log X ∧ log q/log X ≤ (1-log p/log X)/2
  refine ⟨(lt_div_iff₀ L).mpr lp,(div_le_iff₀ L).mpr (by linarith),
    div_le_div_of_nonneg_right le L.le,?_⟩
  have h := (div_lt_iff₀ L).mpr (show log p + 2*log q < 1*log X by linarith)
  rw [add_div,mul_div_assoc] at h
  linarith

def pairWeight (X : ℝ) (v : ℕ × ℕ) :=
  (v.1:ℝ)⁻¹*(innerWeight (exponent X v.1) (exponent X v.2)*(v.2:ℝ)⁻¹)

private theorem eventually_reciprocal_upper :
    ∀ᶠ X : ℝ in atTop, (∑ p ∈ primesBetween X (3/11) (1/3), (p:ℝ)⁻¹) ≤ 2 := by
  have hlog : log (1/3:ℝ) - log (3/11:ℝ) < 2 := by
    rw [← log_div (by norm_num) (by norm_num)]
    linarith [log_le_sub_one_of_pos (by norm_num : (0:ℝ)<(1/3)/(3/11))]
  have hl := (Chen.primeReciprocal_mertens_power_interval (a:=3/11) (b:=1/3)
    (by norm_num) (by norm_num)).eventually (gt_mem_nhds hlog)
  filter_upwards [hl,eventually_gt_atTop (1:ℝ)] with X h hX
  rw [primesBetween,Chen.primeReciprocal_interval_sum_eq (one_lt_rpow hX (by norm_num))
    (rpow_le_rpow_of_exponent_le hX.le (by norm_num))]
  exact h.le

theorem eventually_pairWeight (ε : ℝ) (hε : 0<ε) :
    ∀ᶠ N : ℕ in atTop, (∑ v ∈ rows N, pairWeight (2*(N:ℝ)) v) ≤
      ParameterizedChen.tripleVolume (1/4) + ε := by
  let d := ε/22
  have hd : 0<d := div_pos hε (by norm_num)
  have H : Tendsto (fun N : ℕ => 2*(N:ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.const_mul_atTop (by norm_num : (0:ℝ)<2)
  have di := ((tendsto_inv_atTop_zero.comp (tendsto_rpow_atTop (by norm_num : (0:ℝ)<3/11))).comp H)
    |>.eventually (gt_mem_nhds hd)
  filter_upwards [H.eventually (eventually_gt_atTop (1:ℝ)),H.eventually eventually_reciprocal_upper,
    H.eventually (Chen.eventually_uniform_error_above_rpow (by norm_num : (0:ℝ)<3/11) hd),di]
    with N hX hsum hE hdi
  let X := 2*(N:ℝ)
  have hX0 : 0<X := by linarith
  let P := primesBetween X (3/11) (1/3)
  let U (p : ℕ) := exponent X p
  let Q (p : ℕ) := primesBetween X (U p) ((1-U p)/2)
  let B (p : ℕ) := ({p} : Finset ℕ) ×ˢ (insert p (Q p))
  have hsubset : rows N ⊆ P.biUnion B := by
    rintro ⟨p,q⟩ hm
    have ⟨ha,hb,hc,he⟩ := row_exponents hX hm
    have ⟨_,_,p',_,q',_,hp,hpq,_⟩ := mem_rows.mp hm
    have pp : 0<(p:ℝ) := by exact_mod_cast p'.pos
    have qp : 0<(q:ℝ) := by exact_mod_cast q'.pos
    have upper (r : ℕ) (h : 0<(r:ℝ)) {t : ℝ} (he : exponent X r ≤ t) : (r:ℝ) ≤ X^t := by
      rw [← rpow_exponent (X:=X) hX h]
      exact rpow_le_rpow_of_exponent_le hX.le he
    apply mem_biUnion.mpr
    refine ⟨p,(mem_primesBetween hX0).mpr ⟨hp,upper p pp hb,p'⟩,mem_product.mpr ⟨by simp,?_⟩⟩
    rcases eq_or_lt_of_le hpq with rfl|hlt
    · exact mem_insert_self .. 
    · refine mem_insert_of_mem ((mem_primesBetween hX0).mpr ⟨?_,upper q qp he,q'⟩)
      rw [rpow_exponent hX pp]
      exact_mod_cast hlt
  have hdisj : Set.PairwiseDisjoint (P : Set ℕ) B := by
    intro p _ q _ hpq
    change Disjoint (B p) (B q)
    rw [Finset.disjoint_left]
    rintro ⟨r,s⟩ h k
    exact hpq ((mem_singleton.mp (mem_product.mp h).1).symm.trans (mem_singleton.mp (mem_product.mp k).1))
  have hpositive (p : ℕ) (hp : p∈P) (q : ℕ) (hq : q∈insert p (Q p)) :
      0≤pairWeight X (p,q) := by
    have H := exponent_mem hX hp
    have Q' : exponent X q ∈ Set.Icc (U p) ((1-U p)/2) := by
      rcases mem_insert.mp hq with rfl|h
      · exact ⟨le_rfl,by dsimp [U]; linarith [H.2]⟩
      · exact exponent_mem hX h
    exact mul_nonneg (by positivity) (mul_nonneg (inner_weight_bounds H.1 H.2 Q').1 (by positivity))
  have hbound (p : ℕ) (hp : p∈P) :
      (∑ z ∈ B p, pairWeight X z) ≤ (outerWeight (U p) + 9*d)*(p:ℝ)⁻¹ := by
    have H := exponent_mem hX hp
    have ⟨xp,_,prime⟩ := (mem_primesBetween hX0).mp hp
    have pp : 0<(p:ℝ) := by exact_mod_cast prime.pos
    have nn : p∉Q p := by
      intro h
      have h' := ((mem_primesBetween hX0).mp h).1
      dsimp [U] at h'
      rw [rpow_exponent hX pp] at h'
      exact h'.false
    have diag := (inner_weight_bounds H.1 H.2 (v:=U p) ⟨le_rfl,by linarith [H.2]⟩).2
    have pinv : (p:ℝ)⁻¹ ≤ d :=
      (inv_anti₀ (rpow_pos_of_pos hX0 _) xp.le).trans (le_of_lt hdi)
    have diag' := mul_le_mul diag pinv (inv_nonneg.mpr pp.le) (by norm_num : (0:ℝ)≤3)
    have main := inner_abel hX H.1 H.2 hd.le hE
    dsimp only [B]
    rw [sum_product]
    simp only [sum_singleton,pairWeight,sum_insert nn,← mul_sum]
    calc
      _ = (p:ℝ)⁻¹*(innerWeight (U p) (U p)*(p:ℝ)⁻¹ +
        ∑ q ∈ Q p, innerWeight (U p) (exponent X q)*(q:ℝ)⁻¹) := by ring
      _ ≤ (p:ℝ)⁻¹*(outerWeight (U p)+9*d) := by
        apply mul_le_mul_of_nonneg_left _ (inv_nonneg.mpr pp.le)
        change _ + (∑ q ∈ primesBetween X (U p) ((1-U p)/2), _) ≤ _
        linarith
      _ = _ := mul_comm ..
  calc
    _ ≤ ∑ z ∈ P.biUnion B, pairWeight X z := by
      apply sum_le_sum_of_subset_of_nonneg hsubset
      rintro ⟨p,q⟩ h _
      obtain ⟨k,hk,h⟩ := mem_biUnion.mp h
      obtain ⟨h1,h2⟩ := mem_product.mp h
      obtain rfl := mem_singleton.mp h1
      exact hpositive _ hk q h2
    _ = ∑ p ∈ P, ∑ z ∈ B p, pairWeight X z := sum_biUnion hdisj
    _ ≤ ∑ p ∈ P, (outerWeight (U p)+9*d)*(p:ℝ)⁻¹ := sum_le_sum hbound
    _ ≤ _ := by
      simp_rw [add_mul]
      rw [sum_add_distrib,← mul_sum]
      have hout := outer_abel hX hd.le hE
      have hrec := mul_le_mul_of_nonneg_left hsum (show 0≤9*d by positivity)
      change (∑ p ∈ primesBetween X (3/11) (1/3), outerWeight (exponent X p)*(p:ℝ)⁻¹) +
        9*d*(∑ p ∈ primesBetween X (3/11) (1/3), (p:ℝ)⁻¹) ≤ _
      dsimp only [X] at *
      dsimp only [d] at *
      linarith

end
end Erdos287PrimeTheory.Pure47
