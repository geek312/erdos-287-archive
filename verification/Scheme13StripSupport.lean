import Erdos287

/-! A support check for equation (3). The choice of a factor depends
on the packet but is uniform in both endpoints and in the two tuples. -/
namespace Erdos287.Scheme13SupportAudit
open Finset Real Erdos287GapTheory.AffineSieve LocalModel
open Scheme10Far Scheme11Grouped Scheme12Fibers
open Scheme13Packing Scheme13Packets Scheme13Strip
open scoped Classical
noncomputable section

variable {R : RosserCut} {K t m a b : ℕ}
variable {ι : Type*} [Fintype ι] [DecidableEq ι] {A d e : ι → ℕ}
  {i j : ι} {P T x : ℕ}

theorem active (h : (piece R K m).val t ≠ 0) :
    Anchor R.D t m ∧ Squarefree t ∧ 0 < t := by
  have hr : raw R t ≠ 0 := by
    intro z
    apply h
    rw [piece_value,Scheme12ContractedRosser.coeff_retain]
    change (if key R t = m then raw R t * _ else 0) = _
    simp [z]
  have k : key R t = m := by
    by_contra ne
    apply h
    rw [piece_value,if_neg ne]
  exact ⟨k ▸ (key_spec hr).1,Scheme12ContractedRosser.supported_squarefree R hr,
    (support hr).1⟩

theorem balanced (h : Anchor R.D t m) :
    ∃ a b : ℕ, a*b = m ∧ 0 < a ∧ b ≤ a ∧ (a:ℝ) ≤ √R.D := by
  have ge := Real.one_le_sqrt.mpr R.level.le
  have eq := Real.mul_self_sqrt (zero_le_one.trans R.level.le)
  obtain ⟨u,v,e,hu,hv⟩ := h.fit _ _ ge ge eq
  have hp := h.pos
  rw [← e] at hp
  rcases le_total u v with l|l
  · exact ⟨v,u,(Nat.mul_comm _ _).trans e,
      Nat.pos_of_ne_zero (right_ne_zero_of_mul hp.ne'),l,hv⟩
  · exact ⟨u,v,e,Nat.pos_of_ne_zero (left_ne_zero_of_mul hp.ne'),l,hu⟩

theorem fixed_factor (R : RosserCut) (K m : ℕ) :
    ∃ a : ℕ, 0 < a ∧ (a:ℝ) ≤ √R.D ∧
      ∀ t, (piece R K m).val t ≠ 0 → ∃ b : ℕ, a*b = t ∧
        a.Coprime b ∧ (b:ℝ) ≤ √R.D := by
  have ge := Real.one_le_sqrt.mpr R.level.le
  by_cases ok : ∃ t, (piece R K m).val t ≠ 0
  · obtain ⟨t,h⟩ := ok
    obtain ⟨a,u,e,ha,ord,hu⟩ := balanced (active h).1
    refine ⟨a,ha,hu,?_⟩
    intro v hv
    obtain ⟨av,sq,_⟩ := active hv
    have dv : a ∣ v := (dvd_mul_right a u).trans (e.symm ▸ av.divides)
    obtain ⟨b,rfl⟩ := dv
    have le : √R.D * u ≤ √R.D * a :=
      mul_le_mul_of_nonneg_left (by exact_mod_cast ord) (Real.sqrt_nonneg _)
    have ht := Scheme13PacketSplit.space ge ge
      (Real.mul_self_sqrt (zero_le_one.trans R.level.le)) e le av.tail
    rw [Nat.cast_mul,mul_comm (a:ℝ)] at ht
    exact ⟨b,rfl,(Nat.squarefree_mul_iff.mp sq).1,
      le_of_mul_le_mul_right ht (by exact_mod_cast ha : (0:ℝ) < a)⟩
  · exact ⟨1,one_pos,by simpa using ge,fun t ht => (ok ⟨t,ht⟩).elim⟩

theorem large_term (hd : d ∈ marked T P i j) (he : e ∈ marked T P i j)
    (h : portion true A i j P x d e t ≠ 0) :
    (x:ℝ)^(49/100:ℝ) < (A i:ℝ)*P*T^2*t := by
  have ok : allowed d e P t ∧ ¬low x (A i*modulus d e P t) := by
    by_contra no
    apply h
    simp [portion,no]
  have hq : (x:ℝ)^(49/100:ℝ) < (↑(A i * modulus d e P t):ℝ) :=
    Nat.floor_lt (by positivity) |>.mp (lt_of_not_ge ok.2)
  have u := (modulus_specs (v:=(d,e)) (mem_filter.mp hd).1 (mem_filter.mp he).1 ok.1.1).2.1
  have v : A i*modulus d e P t ≤ A i*P*T^2*t := by
    simp only [modulus,Nat.mul_assoc]
    exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ u))
  exact hq.trans_le (by exact_mod_cast v)

theorem band_factors (R : RosserCut) (K m : ℕ) :
    ∃ a : ℕ, 0 < a ∧ (a:ℝ) ≤ √R.D ∧
    ∀ {A d e : ι → ℕ} {i j : ι} {P T x t : ℕ},
      d ∈ marked T P i j → e ∈ marked T P i j →
      (piece R K m).val t ≠ 0 → portion true A i j P x d e t ≠ 0 →
      ∃ b : ℕ, a*b = t ∧ a.Coprime b ∧ (b:ℝ) ≤ √R.D ∧
        (x:ℝ)^(49/100:ℝ) < (A i:ℝ)*P*T^2*√R.D*a ∧
        (x:ℝ)^(49/100:ℝ) < (A i:ℝ)*P*T^2*√R.D*b := by
  obtain ⟨a,ha,hu,h⟩ := fixed_factor R K m
  refine ⟨a,ha,hu,?_⟩
  intro A d e i j P T x t hd he hp hr
  obtain ⟨b,rfl,c,l⟩ := h t hp
  have w := large_term hd he hr
  rw [Nat.cast_mul] at w
  refine ⟨b,rfl,c,l,w.trans_le ?_,w.trans_le ?_⟩
  · rw [mul_assoc _ (Real.sqrt R.D),mul_comm (a:ℝ) (b:ℝ)]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right l (by positivity)) (by positivity)
  · rw [mul_assoc _ (Real.sqrt R.D)]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hu (by positivity)) (by positivity)

theorem label_bounds (h : Anchor R.D t m) {H : ℝ} (h0 : 0 < H) (gt : H < t) :
    H^2 < R.D*m ∧ H*((t/m:ℕ):ℝ) < R.D := by
  have ht := (pow_lt_pow_left₀ gt h0.le (by decide : 2 ≠ 0)).trans_le h.tail
  refine ⟨ht,?_⟩
  have hm : (0:ℝ) < m := by exact_mod_cast h.pos
  have tp : (0:ℝ) < t := h0.trans gt
  apply lt_of_mul_lt_mul_right _ hm.le
  rw [mul_assoc,← Nat.cast_mul,Nat.div_mul_cancel h.divides]
  exact (mul_lt_mul_of_pos_right gt tp).trans_le (by simpa [sq] using h.tail)

theorem no_initial (hd : d ∈ marked T P i j) (he : e ∈ marked T P i j)
    (budget : (A i:ℝ)*P*T^2*√R.D ≤ (x:ℝ)^(49/100:ℝ)) :
    (piece R K 1).val t * portion true A i j P x d e t = 0 := by
  by_cases hp : (piece R K 1).val t = 0
  · rw [hp,zero_mul]
  have hs : (t:ℝ)^2 ≤ R.D := by simpa using (active hp).1.tail
  have le : (t:ℝ) ≤ √R.D := (Real.le_sqrt (Nat.cast_nonneg _)
    (zero_le_one.trans R.level.le)).mpr hs
  have v : portion true A i j P x d e t = 0 := by
    by_contra hr
    exact (large_term hd he hr).not_ge ((mul_le_mul_of_nonneg_left le (by positivity)).trans budget)
  rw [v,mul_zero]

open Filter Scheme13Limits Scheme13Mertens Scheme13SignedLimit

theorem initial_budget (C : ℝ) {δ b : ℝ}
    (gap : 2*δ+b/2 < 49/100) :
    ∀ᶠ N in atTop, ∀ x : ℕ, N ≤ x →
      C * (↑(cut δ N):ℝ)^2 * √(level b N) ≤ (x:ℝ)^(49/100:ℝ) := by
  let g := 49/100 - (2*δ+b/2)
  have gp : 0 < g := sub_pos.mpr gap
  have top : Tendsto (fun N : ℕ => (N:ℝ)^g) atTop atTop :=
    (tendsto_rpow_atTop gp).comp tendsto_natCast_atTop_atTop
  filter_upwards [top.eventually_ge_atTop C,eventually_gt_atTop 0] with N big n x nx
  have np : 0 < (N:ℝ) := by exact_mod_cast n
  have le : (↑(cut δ N):ℝ) ≤ (N:ℝ)^δ := Nat.floor_le (Real.rpow_nonneg np.le _)
  have e : (↑(cut δ N):ℝ)^2 ≤ (N:ℝ)^(2*δ) := by
    rw [mul_comm (2:ℝ),show (N:ℝ)^(δ*2)=((N:ℝ)^δ)^2 by
      simpa using Real.rpow_mul_natCast np.le δ 2]
    exact pow_le_pow_left₀ (Nat.cast_nonneg _) le 2
  have eq : √(level b N) = (N:ℝ)^(b/2) := by
    unfold level
    rw [Real.sqrt_eq_rpow,← Real.rpow_mul np.le]; congr 1; ring
  calc
    _ ≤ (N:ℝ)^g * (N:ℝ)^(2*δ) * √(level b N) :=
      mul_le_mul_of_nonneg_right (mul_le_mul big e (by positivity)
        (Real.rpow_nonneg np.le _)) (Real.sqrt_nonneg _)
    _ = (N:ℝ)^(49/100:ℝ) := by
      rw [eq,← Real.rpow_add np,← Real.rpow_add np]
      congr 1
      unfold g
      ring
    _ ≤ _ := Real.rpow_le_rpow np.le (by exact_mod_cast nx) (by norm_num)

theorem initial_vanish (A : ι → ℕ) (i j : ι) (P K : ℕ) {b δ : ℝ}
    (hb : 0 < b) (_hd : 0 < δ) (gap : 2*δ+b/2 < 49/100) :
    ∀ᶠ N in atTop, ∀ x : ℕ, N ≤ x → ∀ t : ℕ, ∀ d ∈ marked (cut δ N) P i j,
    ∀ e ∈ marked (cut δ N) P i j,
      (piece (upperCut P N b) K 1).val t * portion true A i j P x d e t = 0 := by
  have small := initial_budget (δ:=δ) (b:=b) ((A i:ℝ)*P) gap
  filter_upwards [small,(level_top hb).eventually_ge_atTop 2] with N h hN x hx t d hd' e he
  apply no_initial hd' he
  rw [upperCut_level hN]
  exact h x hx

theorem margins :
    2*(70167224/1000000000000:ℝ)+(5457899014/10000000000)/2 < 49/100 ∧
    2*(804112866/1000000000000:ℝ)+(5422799621/10000000000)/2 < 49/100 ∧
    2*(15156120281083/216000000000000000:ℝ)+(109157980279197/200000000000000)/2 < 49/100 ∧
    2*(1042130274595957/1296000000000000000:ℝ)+(135569990521589/250000000000000)/2 < 49/100 := by
  norm_num

end
end Erdos287.Scheme13SupportAudit

#print axioms Erdos287.Scheme13SupportAudit.active
#print axioms Erdos287.Scheme13SupportAudit.balanced
#print axioms Erdos287.Scheme13SupportAudit.fixed_factor
#print axioms Erdos287.Scheme13SupportAudit.large_term
#print axioms Erdos287.Scheme13SupportAudit.band_factors
#print axioms Erdos287.Scheme13SupportAudit.label_bounds
#print axioms Erdos287.Scheme13SupportAudit.no_initial
#print axioms Erdos287.Scheme13SupportAudit.initial_budget
#print axioms Erdos287.Scheme13SupportAudit.initial_vanish
#print axioms Erdos287.Scheme13SupportAudit.margins
set_option pp.universes true
set_option pp.fullNames true
set_option pp.explicit true
#check @Erdos287.Scheme13SupportAudit.active
#check @Erdos287.Scheme13SupportAudit.balanced
#check @Erdos287.Scheme13SupportAudit.fixed_factor
#check @Erdos287.Scheme13SupportAudit.large_term
#check @Erdos287.Scheme13SupportAudit.band_factors
#check @Erdos287.Scheme13SupportAudit.label_bounds
#check @Erdos287.Scheme13SupportAudit.no_initial
#check @Erdos287.Scheme13SupportAudit.initial_budget
#check @Erdos287.Scheme13SupportAudit.initial_vanish
#check @Erdos287.Scheme13SupportAudit.margins
