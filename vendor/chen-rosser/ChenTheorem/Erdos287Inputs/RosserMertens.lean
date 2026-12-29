import ChenTheorem.Erdos287Inputs.PrimeBand

/-! Two-sided elementary estimates for reciprocal densities on arbitrary prime boxes. -/

open Finset Filter ArithmeticFunction Erdos287PrimeBand
open scoped Classical
namespace Erdos287RosserMertens
noncomputable section

def atom (p : ℕ) : ℝ := if p.Prime then Real.log p else 0
def tailAtom (d : ℕ) := vonMangoldt d-atom d
def acc (n : ℕ) := ∑ d ∈ Icc 1 n, tailAtom d
def logarithmic (n : ℕ) := ∑ d ∈ Icc 1 n, atom d/(d:ℝ)

lemma tail_nonneg (d : ℕ) : 0≤tailAtom d := by
  by_cases p : d.Prime
  · simp [tailAtom,atom,p,vonMangoldt_apply_prime p]
  · simpa [tailAtom,atom,p] using vonMangoldt_nonneg (n:=d)

lemma bound_acc : ∃ C : ℝ, 1≤C ∧ ∀ n : ℕ, acc n ≤ C*Real.sqrt n := by
  obtain ⟨c,h⟩ := Chebyshev.psi_sub_theta_le_mul_sqrt
  refine ⟨max c 1,le_max_right _ _,fun n => ?_⟩
  have eq : acc n=Chebyshev.psi n-Chebyshev.theta n := by
    have I : Icc 1 n=Ioc 0 n := by ext d; simp only [mem_Icc,mem_Ioc]; omega
    simp only [acc,tailAtom,atom,Chebyshev.psi,Chebyshev.theta,Nat.floor_natCast,I,sum_sub_distrib,sum_filter]
  exact eq ▸ (h n).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.sqrt_nonneg _))

lemma abel (n : ℕ) :
    ∑ d ∈ Icc 1 n, tailAtom d/(d:ℝ) = acc n/(n+1) +
      ∑ d ∈ Icc 1 n, acc d/((d:ℝ)*(d+1)) := by
  induction n with
  | zero => simp [acc]
  | succ n ih =>
    have step : acc (n+1)=acc n+tailAtom (n+1) := by unfold acc; rw [sum_Icc_succ_top (by omega)]
    rw [sum_Icc_succ_top (by omega),ih,sum_Icc_succ_top (f:=fun d : ℕ => acc d/((d:ℝ)*(d+1))) (by omega),step]
    push_cast
    field_simp
    <;> ring

lemma prime_power_bound : ∃ E : ℝ, 0≤E ∧ ∀ n, weighted n-logarithmic n ≤ E := by
  obtain ⟨C,h1,hC⟩ := bound_acc
  have c0 : 0≤C := by linarith
  have su := Real.summable_nat_rpow.mpr (by norm_num : (-3/2:ℝ)< -1)
  let H : ℝ := ∑' k : ℕ,(k:ℝ)^(-3/2:ℝ)
  have hnn : 0≤H := tsum_nonneg (fun k : ℕ => Real.rpow_nonneg (Nat.cast_nonneg k) _)
  refine ⟨C+C*H,by positivity,fun n => ?_⟩
  have a : weighted n-logarithmic n = ∑ d ∈ Icc 1 n, tailAtom d/(d:ℝ) := by
    simp only [weighted,logarithmic,tailAtom,sub_div,sum_sub_distrib]
  rw [a,abel]
  have root : Real.sqrt (n:ℝ) ≤ n+1 := by
    rw [Real.sqrt_le_left (by positivity)]
    nlinarith only [sq_nonneg (n:ℝ),Nat.cast_nonneg (α:=ℝ) n]
  have head : acc n/(n+1) ≤ C := (div_le_iff₀ (by positivity)).mpr ((hC n).trans (mul_le_mul_of_nonneg_left root c0))
  apply add_le_add head
  calc
    _ ≤ ∑ d ∈ Icc 1 n, C*(d:ℝ)^(-3/2:ℝ) := by
      apply sum_le_sum
      intro d hd
      have dp : (0:ℝ)<d := by exact_mod_cast (mem_Icc.mp hd).1
      have e : Real.sqrt (d:ℝ)/((d:ℝ)*(d:ℝ))=(d:ℝ)^(-3/2:ℝ) := by
        rw [Real.sqrt_eq_rpow,←sq,←Real.rpow_natCast,←Real.rpow_sub dp]
        norm_num
      calc
        _ ≤ (C*Real.sqrt (d:ℝ))/((d:ℝ)*(d+1)) := div_le_div_of_nonneg_right (hC d) (by positivity)
        _ ≤ (C*Real.sqrt (d:ℝ))/((d:ℝ)*d) := div_le_div_of_nonneg_left (by positivity) (by positivity) (by nlinarith)
        _ = _ := by rw [mul_div_assoc,e]
    _ ≤ _ := by
      rw [←mul_sum]
      exact mul_le_mul_of_nonneg_left (su.sum_le_tsum _ (fun i _ => Real.rpow_nonneg (Nat.cast_nonneg i) _)) c0

theorem first_mertens : ∃ K : ℝ, 0<K ∧ ∀ n : ℕ, 1≤n →
    Real.log n-K ≤ logarithmic n ∧ logarithmic n ≤ Real.log n+K := by
  obtain ⟨E,hE,ht⟩ := prime_power_bound
  let K := E+Real.log 4+5
  have l : 0≤Real.log 4 := by positivity
  refine ⟨K,by dsimp [K]; linarith,fun n hn => ?_⟩
  have up : logarithmic n ≤ weighted n := sum_le_sum (fun d _ => by
    have v := tail_nonneg d
    dsimp [tailAtom] at v
    exact div_le_div_of_nonneg_right (by linarith) (Nat.cast_nonneg d))
  have h := weighted_bounds hn
  dsimp [K]
  constructor <;> linarith [ht n,h.1,h.2]

def reciprocal (A B : ℕ) : ℝ := ∑ p ∈ (Ioc A B).filter Nat.Prime, 1/(p:ℝ)
def density (A B : ℕ) : ℝ := ∑ p ∈ (Ioc A B).filter Nat.Prime, 1/((p:ℝ)-1)
def invLog (n : ℕ) : ℝ := 1/Real.log n

lemma segment (F v : ℕ → ℝ) {a b : ℕ} (hab : a≤b) :
    ∑ n ∈ Ioc a b,(F n-F (n-1))*v n = F b*v b - F a*v a +
      ∑ n ∈ Ioc a b,F (n-1)*(v (n-1)-v n) := by
  induction b,hab using Nat.le_induction with
  | base => simp
  | succ b hab ih =>
    rw [sum_Ioc_succ_top (by omega),ih,sum_Ioc_succ_top (f:=fun n : ℕ => F (n-1)*(v (n-1)-v n)) (by omega)]
    simp only [Nat.add_sub_cancel]
    ring

lemma telescope (F : ℕ → ℝ) {a b : ℕ} (hab : a≤b) :
    ∑ n ∈ Ioc a b,(F n-F (n-1)) = F b-F a := by
  induction b,hab using Nat.le_induction with
  | base => simp
  | succ b hb ih => rw [sum_Ioc_succ_top (by omega),ih]; simp

lemma abel_bound (F : ℕ → ℝ) (K : ℝ) {a b : ℕ} (ha : 2≤a) (hab : a≤b)
    (hF : ∀ j : ℕ, a≤j → |F j|≤K) :
    |∑ n ∈ Ioc a b,(F n-F (n-1))*invLog n| ≤ 2*K*invLog a := by
  have non (j : ℕ) : 0≤ invLog j := div_nonneg (by norm_num) (Real.log_natCast_nonneg j)
  have mono {n : ℕ} (h : n ∈ Ioc a b) : 0≤ invLog (n-1)-invLog n := by
    have hn := (mem_Ioc.mp h).1
    have p : (1:ℝ)<(n-1:ℕ) := by exact_mod_cast (show 1<n-1 by omega)
    exact sub_nonneg.mpr (one_div_le_one_div_of_le (Real.log_pos p) (Real.log_le_log (by linarith)
      (by exact_mod_cast Nat.sub_le n 1)))
  rw [segment _ _ hab]
  have endB := mul_le_mul_of_nonneg_right (hF b hab) (non b)
  have endA := mul_le_mul_of_nonneg_right (hF a le_rfl) (non a)
  have parts := Finset.abs_sum_le_sum_abs (fun n : ℕ => F (n-1)*(invLog (n-1)-invLog n)) (Ioc a b)
  have ps : (∑ n ∈ Ioc a b,|F (n-1)*(invLog (n-1)-invLog n)|) ≤
      K*(invLog a-invLog b) := by
    have tel := telescope invLog hab
    rw [←neg_sub (invLog b) (invLog a),←tel,←sum_neg_distrib,mul_sum]
    apply sum_le_sum
    intro n hn
    rw [abs_mul,abs_of_nonneg (mono hn),neg_sub]
    exact mul_le_mul_of_nonneg_right (hF _ (by have := (mem_Ioc.mp hn).1; omega)) (mono hn)
  have total := abs_add_le (F b*invLog b-F a*invLog a) (∑ n ∈ Ioc a b,F (n-1)*(invLog (n-1)-invLog n))
  have dif := abs_sub (F b*invLog b) (F a*invLog a)
  rw [abs_mul,abs_mul,abs_of_nonneg (non a),abs_of_nonneg (non b)] at dif
  linarith only [total,dif,parts,ps,endA,endB]

lemma log_quadrature {a b : ℕ} (ha : 2≤a) (hab : a≤b) :
    let T := ∑ n ∈ Ioc a b,(Real.log n-Real.log (n-1:ℕ))*invLog n
    0 ≤ Real.log (Real.log b)-Real.log (Real.log a)-T ∧
    Real.log (Real.log b)-Real.log (Real.log a)-T ≤ invLog a := by
  dsimp only
  let L (j : ℕ) := Real.log j
  let logL (j : ℕ) := Real.log (L j)
  have each (n : ℕ) (hn : n∈Ioc a b) :
      0≤logL n-logL (n-1)-(L n-L (n-1))*invLog n ∧
      logL n-logL (n-1)-(L n-L (n-1))*invLog n ≤ invLog (n-1)-invLog n := by
    have h := (mem_Ioc.mp hn).1
    have p : (1:ℝ)<(n-1:ℕ) := by exact_mod_cast (show 1<n-1 by omega)
    have q : (1:ℝ)<n := by exact_mod_cast (show 1<n by omega)
    have u : 0<L (n-1) := Real.log_pos p
    have v : 0<L n := Real.log_pos q
    have hlog : L (n-1) ≤ L n := Real.log_le_log (by linarith) (by exact_mod_cast Nat.sub_le n 1)
    have step : L n-L (n-1) ≤ 1 := by
      have nn : (n:ℝ)=(n-1:ℕ)+1 := by exact_mod_cast (show n=n-1+1 by omega)
      have h := Real.log_le_sub_one_of_pos (div_pos (by linarith : (0:ℝ)<n) (by linarith : (0:ℝ)<(n-1:ℕ)))
      rw [Real.log_div (by linarith) (by linarith)] at h
      have k : (n:ℝ)/(n-1:ℕ)≤2 := (div_le_iff₀ (by linarith)).mpr (by linarith)
      dsimp [L]; linarith
    have low := Real.one_sub_inv_le_log_of_pos (div_pos v u)
    have up := Real.log_le_sub_one_of_pos (div_pos v u)
    rw [Real.log_div v.ne' u.ne',inv_div] at low
    rw [Real.log_div v.ne' u.ne'] at up
    have diff : 0≤1/L (n-1)-1/L n := sub_nonneg.mpr (one_div_le_one_div_of_le u hlog)
    have prod := mul_le_mul_of_nonneg_right step diff
    change 0≤Real.log (L n)-Real.log (L (n-1))-(L n-L (n-1))*(1/L n) ∧
      Real.log (L n)-Real.log (L (n-1))-(L n-L (n-1))*(1/L n) ≤ 1/L (n-1)-1/L n
    have simpl1 : (L n-L (n-1))*(1/L n)=1-L (n-1)/L n := by field_simp
    have simpl2 : (L n-L (n-1))*(1/L (n-1))=L n/L (n-1)-1 := by field_simp
    rw [mul_sub,simpl1,simpl2,one_mul] at prod
    rw [simpl1]
    constructor <;> linarith
  have total := telescope logL hab
  have zero := sum_nonneg (fun n hn => (each n hn).1)
  have upper := sum_le_sum (fun n hn => (each n hn).2)
  simp only [sum_sub_distrib] at zero upper total
  have vv := telescope invLog hab
  simp only [sum_sub_distrib] at vv
  have non : 0≤ invLog b := div_nonneg (by norm_num) (Real.log_natCast_nonneg b)
  change 0≤logL b-logL a-(∑ n ∈ Ioc a b,(L n-L (n-1))*invLog n) ∧ logL b-logL a-(∑ n ∈ Ioc a b,(L n-L (n-1))*invLog n) ≤ invLog a
  constructor <;> linarith only [total,zero,upper,vv,non]

theorem mertens_interval : ∃ C : ℝ, 0<C ∧ ∀ A B : ℕ, 2≤A → A≤B →
    |density A B-Real.log (Real.log B/Real.log A)| ≤ C/Real.log A+1/A := by
  obtain ⟨K,hK,h⟩ := first_mertens
  refine ⟨2*K+1,by linarith,fun A B ha hab => ?_⟩
  let F (n : ℕ) := logarithmic n-Real.log n
  have hF (j : ℕ) (hj : A≤j) : |F j|≤K := by
    obtain ⟨l,u⟩ := h j (by omega)
    exact abs_le.mpr ⟨by dsimp [F]; linarith,by dsimp [F]; linarith⟩
  have ab := abel_bound F K ha hab hF
  let L (j : ℕ) := Real.log j
  let T := ∑ n ∈ Ioc A B,(L n-L (n-1))*invLog n
  have delta (n : ℕ) (hn : n∈Ioc A B) : F n-F (n-1) = atom n/(n:ℝ)-(L n-L (n-1)) := by
    have pos := (mem_Ioc.mp hn).1
    have eq : logarithmic n=logarithmic (n-1)+atom n/(n:ℝ) := by
      obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show n≠0 by omega)
      change logarithmic (j+1)=logarithmic j+atom (j+1)/((j+1:ℕ):ℝ)
      unfold logarithmic
      rw [sum_Icc_succ_top (by omega)]
    dsimp [F,L]; rw [eq]; ring
  have id : (∑ n ∈ Ioc A B,(F n-F (n-1))*invLog n) = reciprocal A B-T := by
    dsimp only [T,reciprocal]
    rw [sum_filter,←sum_sub_distrib]
    apply sum_congr rfl
    intro n hn
    rw [delta n hn,sub_mul,atom]
    by_cases hp : n.Prime
    · simp only [if_pos hp,sub_left_inj,invLog]
      have lp := Real.log_pos (show (1:ℝ)<n by exact_mod_cast hp.one_lt)
      field_simp
    · simp [hp]
  rw [id] at ab
  have lA := Real.log_pos (show (1:ℝ)<A by exact_mod_cast (show 1<A by omega))
  have lB := Real.log_pos (show (1:ℝ)<B by exact_mod_cast (show 1<B by omega))
  have qu := log_quadrature ha hab
  change 0≤Real.log (Real.log B)-Real.log (Real.log A)-T ∧ Real.log (Real.log B)-Real.log (Real.log A)-T ≤ invLog A at qu
  have diff : 0≤density A B-reciprocal A B ∧ density A B-reciprocal A B≤1/(A:ℝ) := by
    let w (n : ℕ) := 1/((n:ℝ)-1)-1/(n:ℝ)
    have pos (n : ℕ) (hn : n∈Ioc A B) : 0≤w n := by
      have np : (2:ℝ)<n := by exact_mod_cast (show 2<n by have := (mem_Ioc.mp hn).1; omega)
      exact sub_nonneg.mpr (one_div_le_one_div_of_le (by linarith) (by linarith))
    have su : density A B-reciprocal A B = ∑ n ∈ (Ioc A B).filter Nat.Prime,w n := by rw [density,reciprocal,←sum_sub_distrib]
    rw [su]
    refine ⟨sum_nonneg (fun n hn => pos n (mem_filter.mp hn).1),?_⟩
    have full := sum_le_sum_of_subset_of_nonneg (filter_subset Nat.Prime (Ioc A B)) (fun n hn _ => pos n hn)
    apply full.trans
    have tel := telescope (fun k : ℕ => 1/(k:ℝ)) hab
    have same : (∑ n ∈ Ioc A B,w n)= -(∑ n ∈ Ioc A B,(1/(n:ℝ)-1/((n-1:ℕ):ℝ))) := by
      rw [←sum_neg_distrib]
      apply sum_congr rfl
      intro n hn
      dsimp [w]
      rw [Nat.cast_sub (by have := (mem_Ioc.mp hn).1; omega),Nat.cast_one,neg_sub]
    rw [same,tel]
    linarith [show (0:ℝ)≤1/(B:ℝ) by positivity]
  rw [Real.log_div lB.ne' lA.ne']
  obtain ⟨lo,hi⟩ := abs_le.mp ab
  have posA : (0:ℝ)≤1/A := by positivity
  obtain ⟨q0,q1⟩ := qu
  obtain ⟨d0,d1⟩ := diff
  dsimp [invLog] at lo hi q1
  rw [add_div,←mul_one_div (2*K)]
  apply abs_le.mpr
  constructor <;> linarith only [lo,hi,q0,q1,d0,d1,posA,show (0:ℝ)≤1/Real.log A by positivity]

end
end Erdos287RosserMertens
#print axioms Erdos287RosserMertens.first_mertens
#print axioms Erdos287RosserMertens.mertens_interval
