import Erdos287.Scheme13SparseLayouts
import Erdos287.Scheme13System

/-! A presieve small enough for the explicit one-dimensional discrepancy.
Only the selected slopes and the positive differences of slopes occur. -/
namespace Erdos287.Scheme13FarPresieve
open Finset Real Erdos287GapTheory.AffineSieve Scheme11Grouped
open Scheme12ExplicitFar Scheme12FarAssembly Scheme12FarCDF Scheme13SparseLayouts
noncomputable section

variable {ι : Type*} [Fintype ι] {A : ι → ℕ} {K n d : ℕ}

def precut (K : ℕ) := 1000000 * K^2

theorem dy_one (k : ℕ) : 1 ≤ dy k := one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2)

theorem dy_double (k : ℕ) : dy k + dy k = dy (k+1) := by
  unfold dy; rw [pow_succ]; ring

theorem sites_bound {m : ℕ} (hm : m = 2^870) : ((5*m:ℕ):ℝ) ≤ dy 873 := by
  rw [hm,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_pow,Nat.cast_ofNat,show 873=3+870 by rfl]
  unfold dy; rw [pow_add]
  exact mul_le_mul_of_nonneg_right (by norm_num) (by positivity)

theorem log_tower (h : ℕ) : log (tower h) ≤ dy h := by
  unfold tower dy
  rw [Nat.cast_pow,Nat.cast_ofNat,log_pow,Nat.cast_pow,Nat.cast_ofNat]
  exact mul_le_of_le_one_right (by positivity) (by linarith [log_two_lt_d9])

theorem slope_bound (F : Layout d n) (hf : Good F) (z : Fin 5 × Fin n) :
    0 < slopes F z ∧ slopes F z ≤ F.U^2 := by
  have p := Nat.mul_pos F.scale_pos F.step_pos
  exact ⟨Nat.div_pos (Nat.le_of_dvd p (F.site_dvd _ _)) (F.site_bound _ _).1,
    (Nat.div_le_self _ _).trans (by rw [sq]; exact Nat.mul_le_mul_left _ hf.unit)⟩


theorem tower_log_le {u h : ℕ} (hu : 0 < u) (bound : u ≤ tower h) : log u ≤ dy h :=
  (log_le_log (by positivity) (Nat.cast_le.mpr bound)).trans (log_tower _)

theorem log_under_square {a b h : ℕ} (ha : 0 < a) (hab : a ≤ b^2)
    (hb : 0 < b) (ht : b ≤ tower h) : log a ≤ dy (h+1) := by
  have t := log_le_log (by positivity : 0 < (a:ℝ)) (Nat.cast_le.mpr hab)
  rw [Nat.cast_pow,log_pow,Nat.cast_ofNat] at t
  rw [← dy_double, ← two_mul]
  exact t.trans (mul_le_mul_of_nonneg_left (tower_log_le hb ht) (by norm_num))

theorem slope_log (F : Layout d n) (hf : Good F) (z : Fin 5 × Fin n) :
    log (slopes F z) ≤ dy 5263 :=
  log_under_square (h:=5262) (slope_bound F hf z).1 (slope_bound F hf z).2 F.scale_pos hf.limit

theorem presieve_size (ha : ∀ z, 0 < A z) (hi : Function.Injective A)
    {B : ℕ} (hp : 0 < B) (hu : ∀ z, A z ≤ B) (D : ℕ) :
    ∃ W, 0 < W ∧ System A (preMod W D) ∧
      preMod W D ≤ (B^(Fintype.card ι+1))^(Fintype.card ι) * 4^D := by
  let u := fun i j => max (A i-A j) 1
  let row := fun i => A i * ∏ j, u i j
  let W := ∏ i, row i
  have hW : 0 < W := prod_pos fun i _ => Nat.mul_pos (ha i)
    (prod_pos fun _ _ => lt_of_lt_of_le Nat.one_pos (le_max_right _ _))
  have hit (i : ι) : row i ∣ W := dvd_prod_of_mem row (mem_univ i)
  refine ⟨W,hW,from_preMod hW ha hi (fun i => (dvd_mul_right _ _).trans (hit i)) ?_,?_⟩
  · intro i j h
    have dv := dvd_prod_of_mem (u i) (mem_univ j)
    have eq : u i j = A i - A j := max_eq_left (Nat.sub_pos_of_lt h)
    rw [eq] at dv
    exact (dvd_mul_of_dvd_right dv _).trans (hit i)
  · have r (i : ι) : row i ≤ B^(Fintype.card ι+1) := by
      have bd : (∏ j, u i j) ≤ ∏ _j : ι, B :=
        prod_le_prod' fun _ _ => max_le ((Nat.sub_le _ _).trans (hu i)) hp
      rw [prod_const,card_univ] at bd
      rw [pow_succ']
      exact Nat.mul_le_mul (hu i) bd
    have b : W ≤ ∏ _i : ι, B^(Fintype.card ι+1) := prod_le_prod' fun _ _ => r _
    rw [prod_const,card_univ] at b
    exact Nat.mul_le_mul ((Nat.le_of_dvd hW (Nat.prod_primeFactors_dvd _)).trans b)
      (primorial_le_four_pow D)

theorem precut_log (hk : (K:ℝ) ≤ dy 873) :
    ((precut K+1:ℕ):ℝ) ≤ dy 1767 := by
  have e : (1000000:ℝ) ≤ dy 20 := by norm_num [dy]
  have h : (K:ℝ)^2 ≤ dy (873+873) := by
    rw [← dy_add,sq]
    exact mul_self_le_mul_self (by positivity) hk
  have a := mul_le_mul e h (sq_nonneg _) (dy_pos _).le
  rw [dy_add] at a
  unfold precut
  push_cast
  exact (add_le_add a (dy_one (20+(873+873)))).trans_eq (dy_double _)

theorem numeric (hk : (K:ℝ) ≤ dy 873) :
    (K:ℝ)*((K:ℝ)+1)*(2*dy 5262) + ((precut K+1:ℕ):ℝ)*log 4 ≤ dy 7100 := by
  have ka := (add_le_add hk (dy_one 873)).trans_eq (dy_double _)
  have h := mul_le_mul hk ka (by positivity) (dy_pos _).le
  have b := mul_le_mul_of_nonneg_right h (dy_pos 5263).le
  rw [dy_add,dy_add] at b
  have f := mul_le_mul (precut_log hk) (show log 4 ≤ dy 1 by
    rw [show (4:ℝ)=2^2 by norm_num,log_pow,dy,pow_one]
    push_cast; linarith [log_two_lt_d9]) (log_nonneg (by norm_num)) (dy_pos _).le
  rw [dy_add] at f
  have r : 2*dy 5262 = dy 5263 := by rw [two_mul,dy_double]
  rw [r]
  exact (add_le_add (b.trans (dy_mono (by decide : _ ≤ 7099)))
    (f.trans (dy_mono (by decide : _ ≤ 7099)))).trans_eq (dy_double _)

theorem premod_log {U P : ℕ} (hp : 0 < P) (hu : 4 ≤ U) (bound : U ≤ tower 5262)
    (hk : (K:ℝ) ≤ dy 873) (h : P ≤ ((U^2)^(K+1))^K * 4^(precut K+1)) :
    log P ≤ dy 7100 := by
  have up : 0 < U := by omega
  have hg := log_le_log (by positivity : 0 < (P:ℝ)) (Nat.cast_le.mpr h)
  have hs : log U ≤ dy 5262 := tower_log_le (h:=5262) up bound
  rw [Nat.cast_mul,log_mul (by positivity) (by positivity), Nat.cast_pow, Nat.cast_pow,
      Nat.cast_pow, Nat.cast_pow, log_pow,log_pow,log_pow,log_pow] at hg
  push_cast at hg
  refine hg.trans (le_trans ?_ (numeric hk))
  rw [Nat.cast_add,Nat.cast_one]
  rw [mul_assoc (K:ℝ)]
  exact add_le_add (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left hs zero_le_two) (add_nonneg (Nat.cast_nonneg K) zero_le_one))
     (Nat.cast_nonneg K)) le_rfl

theorem small_system {F : Layout d n} (hn : n = 2^870) (hf : Good F) :
    ∃ W, 0 < W ∧
      let P := preMod W (precut (5*n)+1)
      System (slopes F) P ∧ log P ≤ dy 7100 := by
  obtain ⟨W,hw,sys,h⟩ := presieve_size (A:=slopes F) (fun i => (slope_bound F hf i).1)
    hf.different (pow_pos F.scale_pos 2) (fun i => (slope_bound F hf i).2) (precut (5*n)+1)
  rw [Fintype.card_prod,Fintype.card_fin,Fintype.card_fin] at h
  exact ⟨W,hw,sys,premod_log sys.pos hf.lower hf.limit (sites_bound hn) h⟩

end
end Erdos287.Scheme13FarPresieve
