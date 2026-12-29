import Erdos287PrimeTheory.ArityEnvelope
import Erdos287GapTheory.ZeroLogDensity

/-! Cantor counting for the atoms of weight `1/k` at `log k`. -/
namespace Erdos287PrimeTheory

open Finset Filter Erdos287GapTheory Erdos287GapTheory.LogCells
open scoped Topology

def ArityLogPorosity : Prop :=
  ∃ c > (0:ℝ), ∃ H₀ > (0:ℝ), ∃ v₀ : ℝ, ∀ l H : ℝ,
    v₀ ≤ l → H₀ ≤ H → H ≤ Real.log l →
    ∃ x : ℝ, l ≤ x ∧ x+c*H ≤ l+H ∧
      ∀ k : ℕ, k ∈ ExceptionalLengths → ¬(x ≤ Real.log k ∧ Real.log k ≤ x+c*H)

noncomputable def arityMass (X : ℕ) : ℝ := by
  classical
  exact ∑ k ∈ (Icc 1 X).filter (· ∈ ExceptionalLengths), (1:ℝ)/k

private noncomputable def cellA (j : ℕ) : ℝ := by
  classical
  exact ∑ n ∈ (Ico (2^j) (2^(j+1))).filter (· ∈ ExceptionalLengths), (1:ℝ)/n

private theorem cellA_le (j : ℕ) : cellA j ≤ 1 := by
  classical
  let S := (Ico (2^j) (2^(j+1))).filter (· ∈ ExceptionalLengths)
  have bound : S.card ≤ 2^j := by
    simpa [S,Nat.card_Ico,pow_succ,Nat.mul_two] using card_le_card (filter_subset
      (fun n => n ∈ ExceptionalLengths) (Ico (2^j) (2^(j+1))))
  calc
    cellA j ≤ ∑ _n ∈ S, (1:ℝ)/(2^j:ℕ) := by
      apply sum_le_sum
      intro n hn
      exact one_div_le_one_div_of_le (by positivity) (by exact_mod_cast (mem_Ico.mp (mem_filter.mp hn).1).1)
    _ = S.card / (2^j:ℕ) := by simp [div_eq_mul_inv]
    _ ≤ 1 := (div_le_one (by positivity)).mpr (by exact_mod_cast bound)

private theorem blockA_le (a w : ℕ) : blockSum cellA a w ≤ w := calc
  _ ≤ ∑ _i ∈ range w, (1:ℝ) := sum_le_sum (fun i _ => cellA_le (a+i))
  _ = _ := by simp

open scoped Classical in
private theorem blockA_eq (a w : ℕ) : blockSum cellA a w =
    ∑ n ∈ (Ico (2^a) (2^(a+w))).filter (· ∈ ExceptionalLengths), (1:ℝ)/n := by
  induction w with
  | zero => simp [blockSum]
  | succ w ih =>
    have hs : blockSum cellA a (w+1) = blockSum cellA a w + cellA (a+w) := by
      simp [blockSum,sum_range_succ]
    rw [hs,ih]
    simp only [cellA,sum_filter]
    exact sum_Ico_consecutive _
      (Nat.pow_le_pow_right (by decide) (by omega))
      (Nat.pow_le_pow_right (by decide) (by omega))

private theorem mass_le_block {X n : ℕ} (hX : X < 2^n) :
    arityMass X ≤ blockSum cellA 0 n := by
  classical
  rw [blockA_eq]
  unfold arityMass
  apply sum_le_sum_of_subset_of_nonneg _ (by intros; positivity)
  intro k hk
  obtain ⟨hk,he⟩ := mem_filter.mp hk
  obtain ⟨hk₁,hk₂⟩ := mem_Icc.mp hk
  exact mem_filter.mpr ⟨mem_Ico.mpr ⟨by simpa using hk₁,by simpa using hk₂.trans_lt hX⟩,he⟩

private theorem blockA_zero {a w : ℕ}
    (hempty : ∀ k : ℕ, k ∈ ExceptionalLengths →
      ¬((a:ℝ)*Real.log 2 ≤ Real.log k ∧ Real.log k ≤ ((a:ℝ)+w)*Real.log 2)) :
    blockSum cellA a w = 0 := by
  classical
  rw [blockA_eq]
  apply sum_eq_zero
  intro k hk
  obtain ⟨hk,he⟩ := mem_filter.mp hk
  obtain ⟨h₁,h₂⟩ := mem_Ico.mp hk
  exfalso
  apply hempty k he
  have h₁' : (2:ℝ)^a ≤ k := by exact_mod_cast h₁
  have h₂' : (k:ℝ) ≤ 2^(a+w) := by exact_mod_cast h₂.le
  have lo := Real.log_le_log (by positivity) h₁'
  have hi := Real.log_le_log ((by positivity : 0 < (2:ℝ)^a).trans_le h₁') h₂'
  simpa [Real.log_pow] using And.intro lo hi

private theorem find_child {l U c x : ℝ} {b : ℕ} (hU : 0 < U)
    (hcb : 2 ≤ c*b) (hl : l ≤ x) (hr : x+c*((b:ℝ)*U) ≤ l+b*U) :
    ∃ i : ℕ, i < b ∧ x ≤ l+i*U ∧ l+((i:ℝ)+1)*U ≤ x+c*(b*U) := by
  let i := ⌈(x-l)/U⌉₊
  have u₀ : 0 ≤ (x-l)/U := div_nonneg (sub_nonneg.mpr hl) hU.le
  have ilo := (div_le_iff₀ hU).mp (Nat.le_ceil ((x-l)/U))
  have ihi := mul_lt_mul_of_pos_right (Nat.ceil_lt_add_one u₀) hU
  rw [add_mul,div_mul_cancel₀ _ hU.ne',one_mul] at ihi
  have hw := mul_le_mul_of_nonneg_right hcb hU.le
  change x-l ≤ (i:ℝ)*U at ilo
  change (i:ℝ)*U < x-l+U at ihi
  have right : l+((i:ℝ)+1)*U ≤ x+c*(b*U) := by nlinarith
  have iu : (i:ℝ)*U < (b:ℝ)*U := by nlinarith
  have ib : (i:ℝ) < b := (mul_lt_mul_iff_left₀ hU).mp iu
  exact ⟨i,by exact_mod_cast ib,by linarith,right⟩

private theorem log_two_bounds : 1/2 < Real.log 2 ∧ Real.log 2 < 1 := by
  constructor
  · linarith [Real.log_two_gt_d9]
  · linarith [Real.log_two_lt_d9]

private def HasHole (c l H : ℝ) : Prop :=
  ∃ x : ℝ, l ≤ x ∧ x+c*H ≤ l+H ∧
    ∀ k : ℕ, k ∈ ExceptionalLengths → ¬(x ≤ Real.log k ∧ Real.log k ≤ x+c*H)

private theorem single_root {b L j a : ℕ} {c H₀ v₀ : ℝ}
    (hb : 2 ≤ b) (hcb : 2 ≤ c*b) (hL : 0 < L)
    (p : ∀ l H : ℝ, v₀ ≤ l → H₀ ≤ H → H ≤ Real.log l → HasHole c l H)
    (hlow : H₀ ≤ (L:ℝ)*Real.log 2) (hv : v₀ ≤ (a:ℝ)*Real.log 2)
    (ha : 0 < a) (hhigh : ((L*b^j:ℕ):ℝ)*Real.log 2 ≤ Real.log ((a:ℝ)*Real.log 2)) :
    blockSum cellA a (L*b^j) ≤ ((b-1:ℕ):ℝ)^j*L := by
  apply cantor cellA hb _ j a
  · exact fun x _ _ => blockA_le x L
  intro t ht y hy _
  let w := L*b^t
  let D := Real.log 2
  have Dpos : 0 < D := Real.log_pos (by norm_num)
  have hbp : 0 < b := by omega
  have hwp : 0 < w := Nat.mul_pos hL (pow_pos hbp t)
  have hU : 0 < (w:ℝ)*D := mul_pos (by exact_mod_cast hwp) Dpos
  have h₁ : L ≤ b*w := by
    have denom : 1 ≤ b^t := Nat.one_le_pow _ _ hbp
    have lw : L ≤ w := by dsimp [w]; simpa using Nat.mul_le_mul_left L denom
    exact lw.trans (Nat.le_mul_of_pos_left w hbp)
  have h₂ : b*w ≤ L*b^j := by
    simpa [w,pow_succ,Nat.mul_comm,Nat.mul_assoc,Nat.mul_left_comm] using
      Nat.mul_le_mul_left L (Nat.pow_le_pow_right hbp (show t+1 ≤ j by omega))
  have hyl : (a:ℝ)*D ≤ (y:ℝ)*D := mul_le_mul_of_nonneg_right (by exact_mod_cast hy) Dpos.le
  have hH : (b:ℝ)*((w:ℝ)*D) = ((b*w:ℕ):ℝ)*D := by push_cast; ring
  obtain ⟨x,hx₁,hx₂,hempty⟩ := p ((y:ℝ)*D) ((b:ℝ)*((w:ℝ)*D)) (hv.trans hyl)
    (by rw [hH]; exact hlow.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast h₁) Dpos.le))
    (by rw [hH]; exact (mul_le_mul_of_nonneg_right (by exact_mod_cast h₂) Dpos.le).trans
          (hhigh.trans (Real.log_le_log (mul_pos (by exact_mod_cast ha) Dpos) hyl)))
  obtain ⟨i,hi,hi₁,hi₂⟩ := find_child hU hcb hx₁ hx₂
  refine ⟨i,hi,blockA_zero ?_⟩
  intro k hk hmem
  apply hempty k hk
  change (((y+w*i:ℕ):ℝ)*D ≤ Real.log k ∧ Real.log k ≤ (((y+w*i:ℕ):ℝ)+w)*D) at hmem
  push_cast at hmem
  have endpt : ((y:ℝ)+w*i+w)*D = y*D+((i:ℝ)+1)*(w*D) := by ring
  exact ⟨hi₁.trans (by simpa only [add_mul,mul_add,mul_assoc,mul_comm,mul_left_comm] using hmem.1),
    hmem.2.trans (endpt.le.trans hi₂)⟩

private theorem blocks_to_mass {X n a b L j : ℕ} {η : ℝ}
    (hX : X < 2^n) (hb : 0 < b) (hL : 0 < L)
    (he : ((b-1:ℕ):ℝ)^j = ((b:ℝ)^j)^(1-η))
    (hroot : ∀ y ≥ a, blockSum cellA y (L*b^j) ≤ ((b-1:ℕ):ℝ)^j*L) :
    arityMass X ≤ a+((n:ℝ)+(L*b^j:ℕ))/(((b:ℝ)^j)^η) := by
  let w := L*b^j
  let m := n/w+1
  have wp : 0 < w := mul_pos hL (pow_pos hb j)
  have wlo : n < w*m := by
    dsimp [m]
    simpa [Nat.mul_comm] using Nat.lt_mul_div_succ n wp
  have whi : w*m ≤ n+w := by
    dsimp [m]
    rw [Nat.mul_add,Nat.mul_one,Nat.mul_comm w (n/w)]
    exact Nat.add_le_add_right (Nat.div_mul_le_self n w) w
  have mass := mass_le_block (hX.trans_le (Nat.pow_le_pow_right (by decide : 0<2)
    (show n ≤ a+w*m by omega)))
  have parts : blockSum cellA 0 (a+w*m) = blockSum cellA 0 a + blockSum cellA a (w*m) := by
    simp [blockSum,sum_range_add]
  rw [parts,partition] at mass
  have tail : (∑ i ∈ range m, blockSum cellA (a+w*i) w) ≤ m*(((b-1:ℕ):ℝ)^j*L) := by
    calc
      _ ≤ ∑ _i ∈ range m, (((b-1:ℕ):ℝ)^j*L) := sum_le_sum (fun i _ => hroot _ (by omega))
      _ = _ := by simp
  have ppos : 0 < (b:ℝ)^j := pow_pos (by exact_mod_cast hb) j
  have eq : (m:ℝ)*(((b-1:ℕ):ℝ)^j*L) = ((w*m:ℕ):ℝ)/(((b:ℝ)^j)^η) := by
    rw [he,Real.rpow_sub ppos,Real.rpow_one]
    dsimp [w]
    push_cast
    ring
  rw [eq] at tail
  apply mass.trans (add_le_add (blockA_le 0 a) (tail.trans ?_))
  exact div_le_div_of_nonneg_right (by exact_mod_cast whi) (Real.rpow_pos_of_pos ppos η).le

private theorem large_scale_bound {b L : ℕ} {c H₀ v₀ η : ℝ}
    (hb : 2 < b) (hL : 0 < L) (hcb : 2 ≤ c*b) (hbase : H₀ ≤ (L:ℝ)*Real.log 2)
    (ηpos : 0 < η) (ηone : η < 1)
    (hexp : ∀ j : ℕ, ((b-1:ℕ):ℝ)^j = ((b:ℝ)^j)^(1-η))
    (por : ∀ l H : ℝ, v₀ ≤ l → H₀ ≤ H → H ≤ Real.log l → HasHole c l H)
    (X : ℕ) (hX : 0 < X) (T : ℝ) (hXT : Real.log X ≤ T)
    (hT : 1 ≤ T) (hlog : 4*(L:ℝ) ≤ Real.log T) (hv : v₀ ≤ Real.sqrt T) :
    arityMass X ≤ (6+5*(4*(L:ℝ)*b)^η)*T/(Real.log T)^η := by
  let s := Real.log T/(4*L)
  let j := Nat.log b ⌊s⌋₊
  let P := (b:ℝ)^j
  let w := L*b^j
  let a := ⌈2*Real.sqrt T⌉₊
  let n := ⌈2*T⌉₊+1
  have Lpos : 0 < (L:ℝ) := by exact_mod_cast hL
  have Lone : 1 ≤ (L:ℝ) := by exact_mod_cast hL
  have bpos : 0 < b := by omega
  have Ppos : 0 < P := pow_pos (by exact_mod_cast bpos) j
  have sone : 1 ≤ s := (one_le_div (by positivity)).mpr hlog
  have floorpos : 1 ≤ ⌊s⌋₊ := (Nat.one_le_floor_iff s).mpr sone
  have low : P ≤ s := by
    have h := Nat.pow_log_le_self b (by omega : ⌊s⌋₊ ≠ 0)
    have hcast : (b:ℝ)^j ≤ (⌊s⌋₊:ℝ) := by exact_mod_cast h
    exact hcast.trans (Nat.floor_le (by linarith))
  have high : s < P*b := by
    have h := Nat.lt_pow_succ_log_self (by omega : 1 < b) ⌊s⌋₊
    change ⌊s⌋₊ < b^(j+1) at h
    rw [pow_succ] at h
    have hcast : (⌊s⌋₊:ℝ)+1 ≤ (b:ℝ)^j*b := by exact_mod_cast (Nat.succ_le_of_lt h)
    exact (Nat.lt_floor_add_one s).trans_le hcast
  have wR : (w:ℝ) = L*P := by simp [w,P]
  have wmax := (le_div_iff₀ (by positivity : 0 < 4*(L:ℝ))).mp low
  have Hmax : (w:ℝ) ≤ Real.log T/4 := by rw [wR]; nlinarith
  have Hmin := (div_lt_iff₀ (by positivity : 0 < 4*(L:ℝ))).mp high
  have cmp : Real.log T ≤ (4*(L:ℝ)*b)*P := by nlinarith
  have ll : 1 ≤ Real.log T := by linarith
  have tpos : 0 < T := by linarith
  have rpos := Real.sqrt_pos.2 tpos
  have rsq := Real.sq_sqrt tpos.le
  have rone : 1 ≤ Real.sqrt T := by nlinarith
  have alo : 2*Real.sqrt T ≤ (a:ℝ) := Nat.le_ceil _
  have ahi : (a:ℝ) < 2*Real.sqrt T+1 := Nat.ceil_lt_add_one (by positivity)
  have ap : 0 < a := by exact_mod_cast (show (0:ℝ) < a by linarith)
  have Dt := log_two_bounds
  have Dpos := Real.log_pos (by norm_num : (1:ℝ) < 2)
  have alog : Real.sqrt T ≤ (a:ℝ)*Real.log 2 := by
    have hh := mul_le_mul_of_nonneg_left Dt.1.le (Nat.cast_nonneg a)
    linarith
  have blocks (y : ℕ) (hy : a ≤ y) :
      blockSum cellA y w ≤ ((b-1:ℕ):ℝ)^j*L := by
    have ylog : (a:ℝ)*Real.log 2 ≤ (y:ℝ)*Real.log 2 :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast hy) Dpos.le
    apply single_root (by omega) hcb hL por hbase (hv.trans (alog.trans ylog)) (ap.trans_le hy)
    have h := Real.log_le_log rpos (alog.trans ylog)
    rw [Real.log_sqrt tpos.le] at h
    have hw := mul_le_mul_of_nonneg_left Dt.2.le (Nat.cast_nonneg w)
    change (w:ℝ)*Real.log 2 ≤ _
    linarith
  have nlow : 2*T < (n:ℝ) := by
    have h := Nat.le_ceil (2*T)
    dsimp [n]; push_cast; linarith
  have nhi : (n:ℝ) ≤ 4*T := by
    have h := Nat.ceil_lt_add_one (show 0 ≤ 2*T by positivity)
    dsimp [n]; push_cast; linarith
  have cutoff : X < 2^n := by
    have h := mul_le_mul_of_nonneg_left Dt.1.le (Nat.cast_nonneg n)
    have hlt : Real.log X < Real.log ((2:ℝ)^n) := by rw [Real.log_pow]; linarith
    have := (Real.log_lt_log_iff (by exact_mod_cast hX) (by positivity)).mp hlt
    exact_mod_cast this
  have mass := blocks_to_mass cutoff bpos hL (hexp j) blocks
  change arityMass X ≤ a+((n:ℝ)+w)/P^η at mass
  have qpos := Real.rpow_pos_of_pos (by linarith : 0 < Real.log T) η
  have pη := Real.rpow_pos_of_pos Ppos η
  have qle : (Real.log T)^η ≤ 2*Real.sqrt T := by
    have h := Real.log_le_sub_one_of_pos rpos
    rw [Real.log_sqrt tpos.le] at h
    have h' := Real.rpow_le_rpow_of_exponent_le ll ηone.le
    rw [Real.rpow_one] at h'
    linarith
  have head : (a:ℝ)*(Real.log T)^η ≤ 6*T := by
    calc
      _ ≤ (2*Real.sqrt T+1)*(2*Real.sqrt T) :=
        mul_le_mul ahi.le qle qpos.le (by positivity)
      _ ≤ _ := by nlinarith [sq_nonneg (Real.sqrt T-1)]
  have ratio : (Real.log T)^η / P^η ≤ (4*(L:ℝ)*b)^η := by
    apply (div_le_iff₀ pη).mpr
    rw [← Real.mul_rpow (by positivity) Ppos.le]
    exact Real.rpow_le_rpow (by linarith) cmp ηpos.le
  have nw : (n:ℝ)+w ≤ 5*T := by linarith [Real.log_le_sub_one_of_pos tpos]
  apply (le_div_iff₀ qpos).mpr
  calc
    _ ≤ ((a:ℝ)+((n:ℝ)+w)/P^η)*(Real.log T)^η := mul_le_mul_of_nonneg_right mass qpos.le
    _ = (a:ℝ)*(Real.log T)^η + ((n:ℝ)+w)*((Real.log T)^η/P^η) := by ring
    _ ≤ 6*T+(5*T)*(4*(L:ℝ)*b)^η := add_le_add head
      (mul_le_mul nw ratio (div_nonneg qpos.le pη.le) (by positivity))
    _ = _ := by ring

private theorem arityMass_bounds (X : ℕ) : 0 ≤ arityMass X ∧ arityMass X ≤ X := by
  classical
  let S := (Icc 1 X).filter (· ∈ ExceptionalLengths)
  have cardle : S.card ≤ X := by simpa [Nat.card_Icc] using card_le_card (filter_subset
    (fun i => i ∈ ExceptionalLengths) (Icc 1 X))
  constructor
  · exact sum_nonneg (fun _ _ => by positivity)
  calc
    arityMass X ≤ ∑ _k ∈ S, (1:ℝ) := by
      apply sum_le_sum
      intro k hk
      have h : 1 ≤ (k:ℝ) := by exact_mod_cast (mem_Icc.mp (mem_filter.mp hk).1).1
      exact (div_le_one (by linarith)).mpr h
    _ = (S.card:ℝ) := by simp
    _ ≤ X := by exact_mod_cast cardle

/-- A proportional hole in each admissible log interval yields a power saving
in the second logarithm for the reciprocal mass of exceptional arities. -/
theorem arity_density_of_porosity (h : ArityLogPorosity) :
    ∃ C > (0:ℝ), ∃ η > (0:ℝ), ∀ X : ℕ, 16 ≤ X →
      arityMass X ≤ C*Real.log X/(Real.log (Real.log X))^η := by
  obtain ⟨c,hc,H₀,hH,v₀,por⟩ := h
  obtain ⟨b,hb⟩ := exists_nat_gt (max 3 (2/c))
  obtain ⟨L,hL⟩ := exists_nat_gt (max 1 (2*H₀))
  have b₀ : (3:ℝ) < b := (le_max_left ..).trans_lt hb
  have b₂ : 2 < b := by exact_mod_cast (by linarith : (2:ℝ) < b)
  have bscale := (div_lt_iff₀ hc).mp ((le_max_right ..).trans_lt hb)
  have hcb : 2 ≤ c*b := by linarith
  have L₁ : (1:ℝ) < L := (le_max_left ..).trans_lt hL
  have hLp : 0 < L := by exact_mod_cast (by linarith : (0:ℝ) < L)
  have hbase : H₀ ≤ (L:ℝ)*Real.log 2 := by
    have lower := (le_max_right ..).trans_lt hL
    have hh := mul_le_mul_of_nonneg_left log_two_bounds.1.le (Nat.cast_nonneg L)
    linarith
  obtain ⟨η,ηpos,ηone,hexp⟩ := cantor_exponent b₂
  let C₀ := 6+5*(4*(L:ℝ)*b)^η
  have C₀pos : 0 < C₀ := by dsimp [C₀]; positivity
  have Ttop : Tendsto (fun X : ℕ => Real.log X) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have eventual : ∀ᶠ X : ℕ in atTop,
      arityMass X ≤ C₀*Real.log X/(Real.log (Real.log X))^η := by
    filter_upwards [eventually_gt_atTop 0,Ttop.eventually_ge_atTop 1,
      (Real.tendsto_log_atTop.comp Ttop).eventually_ge_atTop (4*(L:ℝ)),
      (Real.tendsto_sqrt_atTop.comp Ttop).eventually_ge_atTop v₀] with X hX ht hlog hv
    exact large_scale_bound b₂ hLp hcb hbase ηpos ηone hexp por X hX _ le_rfl ht hlog hv
  obtain ⟨N,hN⟩ := eventually_atTop.mp eventual
  refine ⟨C₀+N+1,by positivity,η,ηpos,?_⟩
  intro X hX
  have hx : Real.exp 1 < (X:ℝ) := by
    have hh : (16:ℝ) ≤ X := by exact_mod_cast hX
    linarith [Real.exp_one_lt_d9]
  have ht : 1 < Real.log X := (Real.lt_log_iff_exp_lt (by positivity)).mpr hx
  have hll := Real.log_pos ht
  have den := Real.rpow_pos_of_pos hll η
  by_cases hn : N ≤ X
  · apply (hN X hn).trans
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (by linarith) (by linarith)) den.le
  have mle : arityMass X ≤ (N:ℝ) :=
    (arityMass_bounds X).2.trans (by exact_mod_cast (by omega : X ≤ N))
  have dle : (Real.log (Real.log X))^η ≤ Real.log X := by
    by_cases hh : 1 ≤ Real.log (Real.log X)
    · have h := Real.rpow_le_rpow_of_exponent_le hh ηone.le
      rw [Real.rpow_one] at h
      linarith [Real.log_le_sub_one_of_pos (by linarith : 0 < Real.log X)]
    · exact (Real.rpow_le_one hll.le (by linarith) ηpos.le).trans ht.le
  apply (le_div_iff₀ den).mpr
  calc
    _ ≤ (N:ℝ)*(Real.log (Real.log X))^η := mul_le_mul_of_nonneg_right mle den.le
    _ ≤ (N:ℝ)*Real.log X := mul_le_mul_of_nonneg_left dle (Nat.cast_nonneg N)
    _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith) (by linarith)

theorem arity_log_density_zero_of_porosity (h : ArityLogPorosity) :
    Tendsto (fun X : ℕ => arityMass X / Real.log X) atTop (𝓝 0) := by
  obtain ⟨C,_,η,hη,hh⟩ := arity_density_of_porosity h
  have Ttop : Tendsto (fun X : ℕ => Real.log X) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have ll := Real.tendsto_log_atTop.comp Ttop
  have ht := ((tendsto_rpow_atTop hη).comp ll).inv_tendsto_atTop
  apply squeeze_zero' _ _ (by simpa using ht.const_mul C)
  · filter_upwards [Ttop.eventually_ge_atTop 0] with X hX
    exact div_nonneg (arityMass_bounds X).1 hX
  · filter_upwards [eventually_ge_atTop 16,Ttop.eventually_gt_atTop 0] with X hX ht
    apply (div_le_iff₀ ht).mpr
    simpa only [Function.comp_apply,div_eq_mul_inv,mul_assoc,mul_comm,mul_left_comm] using hh X hX

end Erdos287PrimeTheory
