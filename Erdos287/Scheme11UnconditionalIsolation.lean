import Erdos287.Scheme10UnconditionalMaynard
import Erdos287.Scheme10IsolationBridge

/-!
# Natural density of excluded maxima

The positive lower bound from bounded-ratio holes has no analytic
hypotheses. The larger constants use the stated two-scale separation
inputs. The proof counts the intervals below successive exceptional
maxima, retaining the contribution from the smaller scales.
-/

namespace Erdos287.Scheme11Isolation

open Finset Filter Erdos287GapTheory Scheme9Isolation Scheme10Isolation
open scoped Classical
noncomputable section

/-- Positive integers up to X which are excluded as exceptional maxima. -/
def excluded (X : ℕ) := (Icc 1 X).filter (fun M => ¬ ExceptionalMax M)

def lowerDensity (d : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ X : ℕ in atTop, d-ε ≤ ((excluded X).card : ℝ)/X

/-- X ≤ Y are separated if their ratio cannot belong to [r,R] after an onset. -/
def isolation (r R : ℝ) : Prop :=
  ∃ Z : ℕ, ∀ X ≥ Z, ∀ Y : ℕ, r*X ≤ Y → (Y:ℝ) ≤ R*X →
    ¬ (ExceptionalMax X ∧ ExceptionalMax Y)

/-- A good block contributes its full length in addition to the old count. -/
private theorem extend_block {L U X : ℕ} (hl : L ≤ X) (hu : U ≤ X)
    (block : ∀ m : ℕ, L < m → m ≤ U → ¬ ExceptionalMax m) :
    ((excluded L).card : ℝ) + U ≤ ((excluded X).card : ℝ) + L := by
  have dis : Disjoint (excluded L) (Ioc L U) := by
    exact disjoint_left.mpr fun _ h g =>
      ((mem_Ioc.mp g).1).not_ge (mem_Icc.mp (mem_filter.mp h).1).2
  have sub : excluded L ∪ Ioc L U ⊆ excluded X := by
    intro n hn
    rcases mem_union.mp hn with hit | hit
    · obtain ⟨bound,ne⟩ := mem_filter.mp hit
      obtain ⟨l,u⟩ := mem_Icc.mp bound
      exact mem_filter.mpr ⟨mem_Icc.mpr ⟨l,u.trans hl⟩,ne⟩
    · obtain ⟨l,u⟩ := mem_Ioc.mp hit
      exact mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega,u.trans hu⟩,block _ l u⟩
  have size := card_le_card sub
  rw [card_union_of_disjoint dis, Nat.card_Ioc] at size
  exact_mod_cast (show (excluded L).card + U ≤ (excluded X).card + L by omega)

/-- An additive constant absorbs both the onset and integer rounding. -/
private theorem linear_count {a b c : ℝ} (ha : 0 < a) (hab : a < b) (hb : b < 1)
    (sep : isolation (1/b) (1/a)) (slope : c*(1-a) < b-a) :
    ∃ K : ℝ, ∀ X : ℕ, c*X ≤ ((excluded X).card : ℝ) + K := by
  obtain ⟨Z,sep⟩ := sep
  have bp := ha.trans hab
  have hc : c < 1 := by nlinarith
  let δ := b-a-c*(1-a)
  have d : 0 < δ := sub_pos.mpr slope
  let K := max ((Z:ℝ)/a) (1/δ)
  have k : 1/δ ≤ K := le_max_right ..
  refine ⟨K,?_⟩
  intro X
  induction X using Nat.strong_induction_on with
  | h X ih =>
    have xp : (0:ℝ) ≤ X := by positivity
    by_cases tiny : (X:ℝ) ≤ K
    · linarith [mul_le_mul_of_nonneg_right hc.le xp, Nat.cast_nonneg (α:=ℝ) (excluded X).card]
    have pos : (0:ℝ) < X := lt_trans (by positivity : (0:ℝ) < 1/δ) (k.trans_lt (lt_of_not_ge tiny))
    have threshold := (div_le_iff₀ ha).mp ((show (Z:ℝ)/a ≤ K from le_max_left ..).trans (le_of_not_ge tiny))
    have round := (div_le_iff₀ d).mp (k.trans (le_of_not_ge tiny))
    by_cases bad : ExceptionalMax X
    · let L := ⌊a*X⌋₊
      let U := ⌊b*X⌋₊
      have ll : (L:ℝ) ≤ a*X := Nat.floor_le (by positivity)
      have uu : (U:ℝ) ≤ b*X := Nat.floor_le (by positivity)
      have lX : L < X := by
        exact_mod_cast ll.trans_lt (by nlinarith : a*X < X)
      have uX : U ≤ X := by
        exact_mod_cast uu.trans (by nlinarith : b*X ≤ X)
      have block : ∀ m : ℕ, L < m → m ≤ U → ¬ ExceptionalMax m := by
        intro m ml mu em
        have left : a*X < (m:ℝ) := Nat.lt_of_floor_lt ml
        have right : (m:ℝ) ≤ b*X := (by exact_mod_cast mu : (m:ℝ) ≤ U).trans uu
        have zm : Z ≤ m := by exact_mod_cast (show (Z:ℝ) ≤ m by linarith)
        apply sep m zm X _ _ ⟨em,bad⟩
        · rw [div_mul_eq_mul_div,one_mul,div_le_iff₀ bp]
          linarith
        · rw [div_mul_eq_mul_div,one_mul,le_div_iff₀ ha]
          linarith
      have len := extend_block lX.le uX block
      have ur : b*X < (U:ℝ)+1 := Nat.lt_floor_add_one _
      dsimp [δ] at round
      linarith only [round,len,ur,ih L lX,mul_le_mul_of_nonneg_left ll (sub_nonneg.mpr hc.le)]
    · have x : 0 < X := by exact_mod_cast pos
      have lX : X-1 < X := by omega
      have step := extend_block lX.le (le_refl X) (by
        intro m lo hi
        have eq : m = X := by omega
        exact eq.symm ▸ bad)
      have ind := ih (X-1) lX
      rw [Nat.cast_sub x, Nat.cast_one] at step ind
      linarith

/-- At each exceptional Y, the whole interval (aY,bY] is excluded.
The previous count below aY gives the geometric factor 1/(1−a). -/
theorem packing {a b : ℝ} (ha : 0 < a) (hab : a < b) (hb : b < 1)
    (sep : isolation (1/b) (1/a)) :
    lowerDensity ((b-a)/(1-a)) := by
  intro ε he
  let D := (b-a)/(1-a)
  have slope : (D-ε/2)*(1-a) < b-a := by
    have den : 0 < 1-a := by linarith
    exact (lt_div_iff₀ den).mp (show D-ε/2 < D by linarith)
  obtain ⟨K,hK⟩ := linear_count ha hab hb sep slope
  have nt : Tendsto (fun n : ℕ => (n:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  filter_upwards [nt.eventually_ge_atTop (K/(ε/2)),eventually_ge_atTop (1:ℕ)] with X hX pos
  have xp : (0:ℝ) < X := by exact_mod_cast (show 0 < X by omega)
  change D-ε ≤ ((excluded X).card : ℝ)/X
  rw [le_div_iff₀ xp]
  linarith only [hK X,(div_le_iff₀ (by positivity : 0 < ε/2)).mp hX]

/-- A fixed interval of forbidden ratios gives the following density. -/
theorem density_of_isolation {r R : ℝ} (hr : 1 < r) (hR : r < R) (sep : isolation r R) :
    lowerDensity ((1/r-1/R)/(1-1/R)) := by
  have rp : 0 < r := by linarith
  have Rp := rp.trans hR
  apply packing (by positivity) (one_div_lt_one_div_of_lt rp hR)
    ((div_lt_one rp).mpr hr)
  simpa using sep

/-- A family of ratio exclusions is needed here. A fixed isolated
interval, even [1.11,100], is not this hypothesis. -/
theorem density_exp_third
    (family : ∀ r : ℝ, 3/Real.exp 1 < r → ∀ R : ℝ, r < R → isolation r R) :
    lowerDensity (Real.exp 1/3) := by
  intro ε he
  let a := min (ε/4) (Real.exp 1/12)
  let b := Real.exp 1/3-a
  have ep := Real.exp_pos 1
  have ha : 0 < a := by dsimp [a]; positivity
  have ae : a ≤ Real.exp 1/12 := min_le_right ..
  have asmall : a ≤ ε/4 := min_le_left ..
  have hab : a < b := by dsimp [b]; linarith
  have bp := ha.trans hab
  have hb : b < 1 := by dsimp [b]; linarith [Real.exp_one_lt_d9]
  have ratio : 3 / Real.exp 1 < 1/b := by
    rw [div_lt_div_iff₀ ep bp]
    dsimp [b]
    linarith
  have iso := family _ ratio _ (one_div_lt_one_div_of_lt ha hab)
  have den := packing ha hab hb iso
  have low : b-a ≤ (b-a)/(1-a) := by
    rw [le_div_iff₀ (by linarith : 0 < 1-a)]
    nlinarith
  filter_upwards [den (ε/2) (by positivity)] with X hX
  dsimp [b] at low hX
  linarith only [low,asmall,hX]

theorem two_scale_of_supplies {m n N₀ N₁ : ℕ} (F : Grid 1032 m) (H : Grid 1032 n)
    (near : NearSupply F N₀) (far : FarSupply H N₁) :
    ∃ X₀ : ℕ, ∀ X ≥ X₀, ∀ Y : ℕ, 111*X ≤ 100*Y → Y ≤ 100*X →
      ¬ (ExceptionalMax X ∧ ExceptionalMax Y) := by
  refine ⟨max (start F N₀) (start H N₁),?_⟩
  rintro X big Y lo hi ⟨ex,ey⟩
  exact two_scale_isolation F H near far big lo hi ex ey

/-- With 1.11 and 100, repeated packing gives 899/999. -/
theorem density_of_supplies {m n N₀ N₁ : ℕ} (F : Grid 1032 m) (H : Grid 1032 n)
    (near : NearSupply F N₀) (far : FarSupply H N₁) : lowerDensity (899/999) := by
  have iso : isolation (111/100) 100 := by
    obtain ⟨Z,sep⟩ := two_scale_of_supplies F H near far
    refine ⟨Z,?_⟩
    intro X hx Y lo hi
    have n : 111*X ≤ 100*Y := by
      exact_mod_cast (show 111*(X:ℝ) ≤ 100*Y by linarith)
    exact sep X hx Y n (by exact_mod_cast hi)
  convert density_of_isolation (by norm_num) (by norm_num) iso using 1
  norm_num

/-- In particular the one-block bound holds eventually without a rounding loss. -/
theorem explicit_count_of_supplies {m n N₀ N₁ : ℕ} (F : Grid 1032 m) (H : Grid 1032 n)
    (near : NearSupply F N₀) (far : FarSupply H N₁) :
    ∀ᶠ X : ℕ in atTop, (100/111-1/100:ℝ) ≤ ((excluded X).card : ℝ)/X := by
  filter_upwards [density_of_supplies F H near far (1/1000) (by norm_num)] with X hX
  linarith

theorem near701_first_and_arity {m N₀ : ℕ} (F : Grid 1032 m)
    (input : MomentSupply F (initial (G:=701) (by decide)) N₀ 1000000 (40045/10000)) :
    ∃ Z : ℕ, ∀ (A : Finset ℕ) (h : IsExceptionalSet A), Z ≤ A.max' h.nonempty →
      (10934/32875:ℝ) ≤ ((A.min' h.nonempty:ℝ)-1) / A.max' h.nonempty ∧
      (57608/100000:ℝ) < (A.card:ℝ) / A.max' h.nonempty := by
  refine ⟨fineStart F N₀,?_⟩
  intro A h big
  have hp := h.two_le _ (A.max'_mem h.nonempty)
  have xp : (0:ℝ) < A.max' h.nonempty := by exact_mod_cast (show 0 < A.max' h.nonempty by omega)
  refine ⟨(le_div_iff₀ xp).mpr ?_,(lt_div_iff₀ xp).mpr (lower_and_arity_701 F input h big).2⟩
  have ha := h.two_le _ (A.min'_mem h.nonempty)
  have q : 17494400*(A.max' h.nonempty:ℝ) ≤ 52600000*((A.min' h.nonempty-1:ℕ):ℝ) := by
    exact_mod_cast first_701 F input h big
  rw [Nat.cast_sub (by omega : 1 ≤ A.min' h.nonempty),Nat.cast_one] at q
  linarith

-- The root bridge is not importable here. Only this direction is needed.
private theorem ordered {A : Finset ℕ} (h : IsExceptionalSet A) :
    Exceptional A.card (A.max' h.nonempty) := by
  classical
  have hk : 2 ≤ A.card := by
    by_contra! small
    have hp := Finset.card_pos.mpr h.nonempty
    obtain ⟨a, rfl⟩ := Finset.card_eq_one.mp (show A.card = 1 by omega)
    have ha := h.two_le a (by simp)
    have ht := h.sum_inv_eq_one
    simp only [Finset.sum_singleton] at ht
    have hqa : (1 : ℚ) < a := by exact_mod_cast (show 1 < a by omega)
    exact ((div_lt_one (by linarith : (0 : ℚ) < a)).mpr hqa).ne ht
  let s := A.orderEmbOfFin rfl
  have hden : denominators s = A := A.image_orderEmbOfFin_univ rfl
  refine ⟨hk, s, s.strictMono, h.two_le _ (A.orderEmbOfFin_mem rfl _), ?_,
    Finset.orderEmbOfFin_last rfl (by omega), (max_gap_le_iff _).mpr ?_⟩
  · rw [← sum_denominators_reciprocals_rat s.strictMono, hden]
    simpa only [one_div] using h.sum_inv_eq_one
  · intro i
    let j : Fin A.card := ⟨i.val, by omega⟩
    let j' : Fin A.card := ⟨i.val+1, by omega⟩
    change s j' - s j ≤ 2
    by_contra! big
    have hmin := A.min'_le _ (A.orderEmbOfFin_mem rfl j)
    have hmax := A.le_max' _ (A.orderEmbOfFin_mem rfl j')
    have skip (x : ℕ) (hx : s j < x) (hx' : x < s j') : x ∉ A := by
      intro mem
      obtain ⟨i', rfl⟩ := mem_denominators.mp (hden.symm ▸ mem)
      have hj := s.lt_iff_lt.mp hx
      have hj' := s.lt_iff_lt.mp hx'
      change i.val < i'.val at hj
      change i'.val < i.val+1 at hj'
      omega
    rcases h.gap_le_two (s j+1) (by change A.min' _ ≤ s j at hmin; omega)
        (by change s j' ≤ A.max' _ at hmax; omega) with m | m
    · exact skip _ (by omega) (by omega) m
    · exact skip _ (by omega) (by omega) m

private theorem interval_count {Z T : ℝ} {X : ℕ} (lo : 0 ≤ Z)
    (lt : Z ≤ T) (hi : ⌊T⌋₊ ≤ X)
    (empty : ∀ M : ℕ, Z ≤ M → (M:ℝ) ≤ T → M ∉ ExceptionalMaxima) :
    (⌊T⌋₊ : ℝ)-Z ≤ ((excluded X).card:ℝ) := by
  have step := extend_block ((Nat.floor_mono lt).trans hi) hi (by
    intro m lm um
    have ne := empty m (Nat.lt_of_floor_lt lm).le ((Nat.le_floor_iff (lo.trans lt)).mp um)
    rintro ⟨A,h,rfl⟩
    exact ne ⟨A.card,ordered h⟩)
  linarith only [step,Nat.floor_le lo,Nat.cast_nonneg (α:=ℝ) (excluded ⌊Z⌋₊).card]

/-- A hole of ratio 17/16 located somewhere between X/Γ and X
contains at least X/(16Γ)−1 positive integers. Γ is not effective. -/
theorem unconditional_density_gap :
    ∃ Γ : ℝ, 1 < Γ ∧ (∀ X : ℕ, (X:ℝ)/(16*Γ)-1 ≤ ((excluded X).card:ℝ)) ∧
      lowerDensity (1/(16*Γ)) := by
  obtain ⟨Γ,hΓ,holes⟩ := Scheme10.erdos287_maxima_unconditional.1
  have gp : 0 < Γ := by linarith
  have cnt (X : ℕ) : (X:ℝ)/(16*Γ)-1 ≤ ((excluded X).card:ℝ) := by
    obtain ⟨Z,lo,hi,clear⟩ := holes ((X:ℝ)/Γ) (by positivity)
    rw [mul_div_cancel₀ _ gp.ne'] at hi
    have zp := (by positivity : (0:ℝ) ≤ X/Γ).trans lo
    have k := interval_count zp (show Z ≤ 17/16*Z by linarith) (Nat.floor_le_of_le hi)
      (fun m l u hm => clear m l u (Or.inl hm))
    have f := Nat.lt_floor_add_one ((17:ℝ)/16*Z)
    rw [mul_comm (16:ℝ),← div_div]
    linarith
  refine ⟨Γ,hΓ,cnt,?_⟩
  intro ε he
  have nt : Tendsto (fun n : ℕ => (n:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  filter_upwards [nt.eventually_ge_atTop (1/ε),eventually_ge_atTop (1:ℕ)] with X hx pos
  have xp : (0:ℝ) < X := by exact_mod_cast (show 0 < X by omega)
  rw [le_div_iff₀ xp]
  have one := (div_le_iff₀ he).mp hx
  rw [sub_mul,div_mul_eq_mul_div,one_mul]
  linarith only [one,cnt X]

/-- Arbitrarily large holes in logarithmic coordinates prove upper
natural density one for the complement, independently of any new sieve. -/
theorem unconditional_upper_density (ε : ℝ) (he : 0 < ε) :
    ∃ᶠ X : ℕ in atTop, 1-ε ≤ ((excluded X).card:ℝ)/X := by
  obtain ⟨c,hc,H₀,hH,v₀,por⟩ := Scheme10.joint_porosity_unconditional
  let H := max H₀ (Real.log (2/ε)/c)
  let l := max v₀ (max (Real.exp H) 1)
  apply frequently_atTop.mpr
  intro N
  let L := max l (Real.log ((N:ℝ)+1))
  have ll : l ≤ L := le_max_left ..
  have lv : v₀ ≤ l := le_max_left ..
  have el : Real.exp H ≤ l := le_trans (le_max_left ..) (le_max_right ..)
  have lp := (Real.exp_pos _).trans_le (el.trans ll)
  obtain ⟨x,lx,_,clear⟩ := por L H (lv.trans ll) (le_max_left ..)
    ((Real.le_log_iff_exp_le lp).mpr (el.trans ll))
  let Z := Real.exp x
  let T := Real.exp (x+c*H)
  let X := ⌊T⌋₊
  have zp : 0 < Z := Real.exp_pos _
  have zt : Z ≤ T := Real.exp_le_exp.mpr
    (le_add_of_nonneg_right (mul_nonneg hc.le (hH.le.trans (le_max_left ..))))
  have nz : (N:ℝ)+1 ≤ Z := (Real.log_le_iff_le_exp (by positivity)).mp
    ((show Real.log ((N:ℝ)+1) ≤ L from le_max_right ..).trans lx)
  have nx : N+1 ≤ X := Nat.le_floor (by push_cast; exact nz.trans zt)
  have xp : (1:ℝ) ≤ X := by exact_mod_cast (show 1 ≤ X by omega)
  have cnt : (X:ℝ) - Z ≤ ((excluded X).card:ℝ) := by
    refine interval_count zp.le zt le_rfl ?_
    intro m lm um hm
    exact clear m (Or.inl hm) ⟨(Real.le_log_iff_exp_le (zp.trans_le lm)).mpr lm,
      (Real.log_le_iff_le_exp (zp.trans_le lm)).mpr um⟩
  have cap : Real.log (2/ε) ≤ c*H := by
    rw [mul_comm]
    exact (div_le_iff₀ hc).mp (le_max_right ..)
  have gain := (Real.log_le_iff_le_exp (by positivity : (0:ℝ) < 2/ε)).mp cap
  have two : Z*2 ≤ T*ε := by
    dsimp [T]
    rw [Real.exp_add,mul_assoc]
    exact mul_le_mul_of_nonneg_left ((div_le_iff₀ he).mp gain) zp.le
  have small : T ≤ 2*(X:ℝ) := by
    have f : T < (X:ℝ)+1 := Nat.lt_floor_add_one _
    linarith
  refine ⟨X,by omega,(le_div_iff₀ (by linarith : (0:ℝ) < X)).mpr ?_⟩
  linarith only [cnt,two,mul_le_mul_of_nonneg_right small he.le]

end
end Erdos287.Scheme11Isolation
