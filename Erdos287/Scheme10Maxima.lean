import Erdos287PrimeTheory.AritySpaceSynthesis

/-! The arity holes automatically work for both sets of exceptional parameters
after trimming log 3 from the left. The dyadic counting proof below is the
maxima specialization of ArityCantor.lean. It uses the existing LogCells.cell,
dyadic_mass, cantor and cantor_exponent, and imposes no finite reduction. -/
namespace Erdos287.Scheme10Maxima

open Finset Filter Erdos287GapTheory Erdos287GapTheory.LogCells Erdos287PrimeTheory
open scoped Topology

def JointPorosity : Prop :=
  ∃ c > (0:ℝ), ∃ H₀ > (0:ℝ), ∃ v₀ : ℝ, ∀ l H : ℝ,
    v₀ ≤ l → H₀ ≤ H → H ≤ Real.log l →
    ∃ x : ℝ, l ≤ x ∧ x+c*H ≤ l+H ∧
      ∀ k : ℕ, k ∈ ExceptionalMaxima ∪ ExceptionalLengths →
        ¬(x ≤ Real.log k ∧ Real.log k ≤ x+c*H)

/-- For each multiplicative interval omit the same subinterval for both parameters.
In log coordinates the admissible widths lose only the additive constant log 3. -/
theorem joint_of_arity (h : ArityLogPorosity) : JointPorosity := by
  obtain ⟨c,hc,H₀,hH,v₀,por⟩ := h
  refine ⟨c/2,by positivity,max H₀ (2*Real.log 3/c),hH.trans_le (le_max_left ..),v₀,?_⟩
  intro l H hl hh hh'
  obtain ⟨x,hx,hx',empty⟩ := por l H hl ((le_max_left ..).trans hh) hh'
  have trim := (div_le_iff₀ hc).mp ((le_max_right ..).trans hh)
  have pos := Real.log_pos (by norm_num : (1:ℝ)<3)
  refine ⟨x+Real.log 3,by linarith,by linarith,?_⟩
  intro M hm hM
  rcases hm with ⟨k,hk⟩|hm
  · have kpos : 0 < (k:ℝ) := by exact_mod_cast (show 0<k by have := hk.choose;omega)
    have ml : (k:ℝ) ≤ M := by exact_mod_cast exceptional_length_le_max hk
    have high : (M:ℝ) ≤ k*3 := by linarith [(exceptional_arity_envelope hk).2]
    have u := Real.log_le_log (kpos.trans_le ml) high
    rw [Real.log_mul kpos.ne' (by norm_num)] at u
    exact empty k ⟨M,hk⟩ ⟨by linarith [hM.1],by linarith [hM.2,Real.log_le_log kpos ml]⟩
  · exact empty M hm ⟨by linarith [hM.1],by linarith [hM.2]⟩

def MaximaPorosity : Prop :=
  ∃ c > (0:ℝ), ∃ H₀ > (0:ℝ), ∃ v₀ : ℝ, ∀ l H : ℝ,
    v₀ ≤ l → H₀ ≤ H → H ≤ Real.log l →
    ∃ x : ℝ, l ≤ x ∧ x+c*H ≤ l+H ∧
      ∀ k : ℕ, k ∈ ExceptionalMaxima → ¬(x ≤ Real.log k ∧ Real.log k ≤ x+c*H)

private theorem block_le (a w : ℕ) : blockSum cell a w ≤ w := calc
  _ ≤ ∑ _i ∈ range w, (1:ℝ) := sum_le_sum (fun i _ => cell_le_one (a+i))
  _ = _ := by simp

private theorem mass_le_block {X n : ℕ} (hX : X < 2^n) :
    exceptionalMass X ≤ blockSum cell 0 n := by
  classical
  rw [dyadic_mass]
  unfold exceptionalMass
  apply sum_le_sum_of_subset_of_nonneg _ (by intros; positivity)
  intro k hk
  obtain ⟨hk,he⟩ := mem_filter.mp hk
  obtain ⟨hk₁,hk₂⟩ := mem_Icc.mp hk
  exact mem_filter.mpr ⟨mem_Ico.mpr ⟨by simpa using hk₁,by simpa using hk₂.trans_lt hX⟩,he⟩

private theorem block_zero {a w : ℕ}
    (hempty : ∀ k : ℕ, k ∈ ExceptionalMaxima →
      ¬((a:ℝ)*Real.log 2 ≤ Real.log k ∧ Real.log k ≤ ((a:ℝ)+w)*Real.log 2)) :
    blockSum cell a w = 0 := by
  classical
  rw [dyadic_mass]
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
    ∀ k : ℕ, k ∈ ExceptionalMaxima → ¬(x ≤ Real.log k ∧ Real.log k ≤ x+c*H)

private theorem single_root {b L j a : ℕ} {c H₀ v₀ : ℝ}
    (hb : 2 ≤ b) (hcb : 2 ≤ c*b) (hL : 0 < L)
    (p : ∀ l H : ℝ, v₀ ≤ l → H₀ ≤ H → H ≤ Real.log l → HasHole c l H)
    (hlow : H₀ ≤ (L:ℝ)*Real.log 2) (hv : v₀ ≤ (a:ℝ)*Real.log 2)
    (ha : 0 < a) (hhigh : ((L*b^j:ℕ):ℝ)*Real.log 2 ≤ Real.log ((a:ℝ)*Real.log 2)) :
    blockSum cell a (L*b^j) ≤ ((b-1:ℕ):ℝ)^j*L := by
  apply cantor cell hb _ j a
  · exact fun x _ _ => block_le x L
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
  refine ⟨i,hi,block_zero ?_⟩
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
    (hroot : ∀ y ≥ a, blockSum cell y (L*b^j) ≤ ((b-1:ℕ):ℝ)^j*L) :
    exceptionalMass X ≤ a+((n:ℝ)+(L*b^j:ℕ))/(((b:ℝ)^j)^η) := by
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
  have parts : blockSum cell 0 (a+w*m) = blockSum cell 0 a + blockSum cell a (w*m) := by
    simp [blockSum,sum_range_add]
  rw [parts,partition] at mass
  have tail : (∑ i ∈ range m, blockSum cell (a+w*i) w) ≤ m*(((b-1:ℕ):ℝ)^j*L) := by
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
  apply mass.trans (add_le_add (block_le 0 a) (tail.trans ?_))
  exact div_le_div_of_nonneg_right (by exact_mod_cast whi) (Real.rpow_pos_of_pos ppos η).le

private theorem large_scale_bound {b L : ℕ} {c H₀ v₀ η : ℝ}
    (hb : 2 < b) (hL : 0 < L) (hcb : 2 ≤ c*b) (hbase : H₀ ≤ (L:ℝ)*Real.log 2)
    (ηpos : 0 < η) (ηone : η < 1)
    (hexp : ∀ j : ℕ, ((b-1:ℕ):ℝ)^j = ((b:ℝ)^j)^(1-η))
    (por : ∀ l H : ℝ, v₀ ≤ l → H₀ ≤ H → H ≤ Real.log l → HasHole c l H)
    (X : ℕ) (hX : 0 < X) (T : ℝ) (hXT : Real.log X ≤ T)
    (hT : 1 ≤ T) (hlog : 4*(L:ℝ) ≤ Real.log T) (hv : v₀ ≤ Real.sqrt T) :
    exceptionalMass X ≤ (6+5*(4*(L:ℝ)*b)^η)*T/(Real.log T)^η := by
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
      blockSum cell y w ≤ ((b-1:ℕ):ℝ)^j*L := by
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
  change exceptionalMass X ≤ a+((n:ℝ)+w)/P^η at mass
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

private theorem exceptionalMass_bounds (X : ℕ) : 0 ≤ exceptionalMass X ∧ exceptionalMass X ≤ X := by
  classical
  let S := (Icc 1 X).filter (· ∈ ExceptionalMaxima)
  have cardle : S.card ≤ X := by simpa [Nat.card_Icc] using card_le_card (filter_subset
    (fun i => i ∈ ExceptionalMaxima) (Icc 1 X))
  constructor
  · exact sum_nonneg (fun _ _ => by positivity)
  calc
    exceptionalMass X ≤ ∑ _k ∈ S, (1:ℝ) := by
      apply sum_le_sum
      intro k hk
      have h : 1 ≤ (k:ℝ) := by exact_mod_cast (mem_Icc.mp (mem_filter.mp hk).1).1
      exact (div_le_one (by linarith)).mpr h
    _ = (S.card:ℝ) := by simp
    _ ≤ X := by exact_mod_cast cardle

/-- A proportional hole in each admissible log interval yields a power saving
in the second logarithm for the reciprocal mass of exceptional maxima. -/
theorem maxima_density_of_porosity (h : MaximaPorosity) :
    ∃ C > (0:ℝ), ∃ η > (0:ℝ), ∀ X : ℕ, 16 ≤ X →
      exceptionalMass X ≤ C*Real.log X/(Real.log (Real.log X))^η := by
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
      exceptionalMass X ≤ C₀*Real.log X/(Real.log (Real.log X))^η := by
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
  have mle : exceptionalMass X ≤ (N:ℝ) :=
    (exceptionalMass_bounds X).2.trans (by exact_mod_cast (by omega : X ≤ N))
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

theorem maxima_log_density_zero_of_porosity (h : MaximaPorosity) :
    Tendsto (fun X : ℕ => exceptionalMass X / Real.log X) atTop (𝓝 0) := by
  obtain ⟨C,_,η,hη,hh⟩ := maxima_density_of_porosity h
  have Ttop : Tendsto (fun X : ℕ => Real.log X) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have ll := Real.tendsto_log_atTop.comp Ttop
  have ht := ((tendsto_rpow_atTop hη).comp ll).inv_tendsto_atTop
  apply squeeze_zero' _ _ (by simpa using ht.const_mul C)
  · filter_upwards [Ttop.eventually_ge_atTop 0] with X hX
    exact div_nonneg (exceptionalMass_bounds X).1 hX
  · filter_upwards [eventually_ge_atTop 16,Ttop.eventually_gt_atTop 0] with X hX ht
    apply (div_le_iff₀ ht).mpr
    simpa only [Function.comp_apply,div_eq_mul_inv,mul_assoc,mul_comm,mul_left_comm] using hh X hX


open Real

/-- Every multiplicative window of a fixed width contains an simultaneously free
closed interval of endpoint ratio 17/16. -/
def MaximaBoundedRatioHoles : Prop :=
  ∃ Γ > (1:ℝ), ∀ X : ℝ, 0 ≤ X → ∃ Z : ℝ,
    X ≤ Z ∧ (17/16:ℝ)*Z ≤ Γ*X ∧
      ∀ k : ℕ, Z ≤ k → (k:ℝ) ≤ (17/16:ℝ)*Z → k ∉ ExceptionalMaxima ∪ ExceptionalLengths

theorem joint_bounded_ratio (h : JointPorosity) : MaximaBoundedRatioHoles := by
  obtain ⟨c,hc,H₀,hH,v₀,por⟩ := h
  let r : ℝ := 17/16
  have rpos : 0 < r := by norm_num [r]
  let H := max H₀ (log r/c)
  have Hpos : 0 < H := hH.trans_le (le_max_left ..)
  have span : log r ≤ c*H := by
    have hh := (div_le_iff₀ hc).mp (show log r/c ≤ H from le_max_right ..)
    linarith
  let V := max v₀ (exp H)
  have Vpos : 0 < V := (exp_pos H).trans_le (le_max_right ..)
  have Hhole (Y : ℝ) (hy : exp V ≤ Y) :
      ∃ Z : ℝ, Y ≤ Z ∧ r*Z ≤ exp H*Y ∧
        ∀ k : ℕ, Z ≤ k → (k:ℝ) ≤ r*Z → k ∉ ExceptionalMaxima ∪ ExceptionalLengths := by
    have yp : 0 < Y := (exp_pos _).trans_le hy
    have ylog : V ≤ log Y := (le_log_iff_exp_le yp).mpr hy
    have lpos := Vpos.trans_le ylog
    obtain ⟨x,hx₁,hx₂,empty⟩ := por (log Y) H ((le_max_left ..).trans ylog)
      (le_max_left ..) ((le_log_iff_exp_le lpos).mpr ((le_max_right ..).trans ylog))
    have er : exp (x+log r) = r*exp x := by rw [exp_add,exp_log rpos,mul_comm]
    have ey : exp (log Y+H) = exp H*Y := by rw [exp_add,exp_log yp,mul_comm]
    refine ⟨exp x,by simpa [exp_log yp] using exp_le_exp.mpr hx₁,?_,?_⟩
    · rw [← er,← ey]
      exact exp_le_exp.mpr (by linarith)
    · intro k hlo hhi hk
      have kp : (0:ℝ) < k := (exp_pos x).trans_le hlo
      apply empty k hk
      refine ⟨(le_log_iff_exp_le kp).mpr hlo,?_⟩
      apply (log_le_iff_le_exp kp).mpr
      exact hhi.trans (er ▸ exp_le_exp.mpr (by linarith : x+log r ≤ x+c*H))
  let Γ := max r (exp H * exp V)
  have Γr : r ≤ Γ := le_max_left .. 
  have Γ₁ : 1 < Γ := (show 1 < r by norm_num [r]).trans_le Γr
  have HΓ : exp H ≤ Γ := by
    have hh := mul_le_mul_of_nonneg_left ((Real.one_le_exp_iff).mpr Vpos.le) (exp_pos H).le
    exact (by simpa using hh : exp H ≤ exp H*exp V).trans (le_max_right ..)
  refine ⟨Γ,Γ₁,?_⟩
  intro X hX
  by_cases small : X < 1
  · refine ⟨X,le_rfl,mul_le_mul_of_nonneg_right Γr hX,?_⟩
    intro k _ hu
    have hr : r*X < 2 := by dsimp [r]; linarith
    have kl : k < 2 := by exact_mod_cast hu.trans_lt hr
    rintro (⟨j,hj⟩|he)
    · have h := (exceptional_arity_cutoffs hj).2
      omega
    · exact exceptional_arity_excluded (by omega : k ≤ 2*10^200) he
  by_cases large : exp V ≤ X
  · obtain ⟨Z,h₁,h₂,he⟩ := Hhole X large
    exact ⟨Z,h₁,h₂.trans (mul_le_mul_of_nonneg_right HΓ hX),he⟩
  obtain ⟨Z,h₁,h₂,he⟩ := Hhole (exp V) le_rfl
  have GX : Γ ≤ Γ*X := by
    simpa using mul_le_mul_of_nonneg_left (le_of_not_gt small) (by linarith : 0 ≤ Γ)
  exact ⟨Z,(le_of_not_ge large).trans h₁,h₂.trans ((le_max_right ..).trans GX),he⟩

def MaximaConclusion : Prop :=
  MaximaBoundedRatioHoles ∧
  (∃ C > (0:ℝ), ∃ η > (0:ℝ), ∀ X : ℕ, 16 ≤ X →
      exceptionalMass X ≤ C*log X/(log (log X))^η) ∧
  Tendsto (fun X : ℕ => exceptionalMass X / log X) atTop (𝓝 0)

theorem maxima_of_supply (s : Erdos287PrimeTheory.ConstellationSupply400) : MaximaConclusion := by
  have joint := joint_of_arity (arity_log_holes_of_supply 399 s)
  have p : MaximaPorosity := by
    obtain ⟨c,hc,H₀,hH,v₀,por⟩ := joint
    refine ⟨c,hc,H₀,hH,v₀,?_⟩
    intro l H hl hh hh'
    obtain ⟨x,hx,hx',empty⟩ := por l H hl hh hh'
    exact ⟨x,hx,hx',fun k hk => empty k (Or.inl hk)⟩
  exact ⟨joint_bounded_ratio joint,maxima_density_of_porosity p,maxima_log_density_zero_of_porosity p⟩

end Erdos287.Scheme10Maxima
