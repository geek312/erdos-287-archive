import Erdos287GapTheory.CubeMoments

namespace Erdos287GapTheory.Maynard.Cube
open Finset MeasureTheory Set
open scoped Topology
noncomputable section
set_option maxRecDepth 32768

/-- After one integration the coefficients are rational until the common
factorial of degree fifteen is restored. -/
abbrev RTerm := ℕ×ℕ×ℚ
def marginalTerms (t : Term) : List RTerm :=
  (List.range (t.2.1+1)).map fun j => (2*j+t.1+1,t.2.1-j,
    (t.2.2:ℚ)*(t.2.1.choose j)*(2*j).factorial*t.1.factorial/(2*j+t.1+1).factorial)
def evalQ (L : List RTerm) (s z : ℂ) : ℂ :=
  (L.map fun t => (t.2.2:ℂ)*s^t.1*z^t.2.1).sum
def coeff (L : List RTerm) (k : ℕ×ℕ) : ℚ :=
  (L.map fun t => if (t.1,t.2.1)=k then t.2.2 else 0).sum

private theorem coefficients_eval (L : List RTerm) (K : Finset (ℕ×ℕ)) (s z : ℂ)
    (hK : ∀ t∈L,(t.1,t.2.1)∈K) :
    evalQ L s z = ∑ k∈K,(coeff L k:ℂ)*s^k.1*z^k.2 := by
  induction L with
  | nil => simp [evalQ,coeff]
  | cons t L ih =>
    have he : (t.1,t.2.1)∈K := hK _ (by simp)
    have h := ih (fun u hu => hK _ (List.mem_cons_of_mem _ hu))
    have c (k) : (coeff (t::L) k:ℂ) = (if (t.1,t.2.1)=k then (t.2.2:ℂ) else 0)+(coeff L k:ℂ) := by
      by_cases H : (t.1,t.2.1)=k <;> simp [coeff,H]
    simp_rw [c,add_mul,sum_add_distrib]
    change _+evalQ L s z = _
    rw [h]; congr 1
    rw [sum_eq_single (t.1,t.2.1) (fun k _ hk => by simp [Ne.symm hk]) (by simp [he])]
    simp

def raw := Short.witness.flatMap marginalTerms
def tab : List RTerm := (integrateNumerator 14 Short.witness).map fun t =>
    (t.1,t.2.1,(t.2.2:ℚ)/(15:ℕ).factorial)
private def keys := (indices 15).toFinset

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem certificate :
    (raw.all fun t => (t.1,t.2.1)∈keys) = true ∧
    (tab.all fun t => (t.1,t.2.1)∈keys) = true ∧
    ∀ k∈keys,coeff raw k=coeff tab k := by decide +kernel

theorem raw_eq_tab (s z : ℂ) : evalQ raw s z=evalQ tab s z := by
  have H := certificate
  rw [coefficients_eval raw keys s z (fun t ht => of_decide_eq_true (List.all_eq_true.mp H.1 t ht)),
    coefficients_eval tab keys s z (fun t ht => of_decide_eq_true (List.all_eq_true.mp H.2.1 t ht))]
  exact sum_congr rfl fun k hk => by rw [H.2.2 k hk]

private theorem marginal_basis {n a b : ℕ} (ha : a≠0) (x : V n)
    (hx : x∈Set.Icc (0:V n) 1) (i : Fin (n+1)) :
    let s := max (1-∑ j,x j) 0
    let v := ∑ j,(x j)^2
    (∫ t in (0:ℝ)..1,basis a b 1 (i.insertNth (α:=fun _ => ℝ) t x)) =
      ∑ j∈Finset.range (b+1), (b.choose j:ℂ)*(v:ℂ)^(b-j)*(s:ℂ)^(2*j+a+1)*
        (((2*j).factorial:ℂ)*a.factorial/((2*j+a+1).factorial:ℂ)) := by
  intro s v
  let u := 1-∑ j,x j
  have h0 : 0 ≤ s := le_max_right _ _
  have h1 : s≤1 := max_le (by linarith [sum_nonneg (s:=Finset.univ) (f:=x) (fun j _ => hx.1 j)]) zero_le_one
  have pt (t : ℝ) : basis a b 1 (i.insertNth (α:=fun _ => ℝ) t x) =
      ((max (u-t) 0:ℝ):ℂ)^a*((t:ℂ)^2+(v:ℂ))^b := by
    unfold basis
    rw [i.sum_univ_succAbove (fun j => i.insertNth (α:=fun _ => ℝ) t x j),i.sum_univ_succAbove (fun j => (i.insertNth (α:=fun _ => ℝ) t x j)^2)]
    simp [Fin.insertNth_apply_same,Fin.insertNth_apply_succAbove,u,v,sub_sub,add_comm]
  let f := fun t : ℝ => ((max (u-t) 0:ℝ):ℂ)^a*((t:ℂ)^2+(v:ℂ))^b
  have hc : Continuous f := by dsimp [f]; fun_prop
  have tail : (∫ t in s..1,f t)=0 := by
    rw [← intervalIntegral.integral_zero (a:=s) (b:=1) (E:=ℂ)]
    apply intervalIntegral.integral_congr
    intro t ht; rw [uIcc_of_le h1] at ht
    simp [f,max_eq_right (sub_nonpos.mpr ((le_max_left u 0).trans ht.1)),ha]
  simp_rw [pt]
  change (∫ t in (0:ℝ)..1,f t)=_
  rw [← intervalIntegral.integral_add_adjacent_intervals (hc.intervalIntegrable 0 s)
    (hc.intervalIntegrable s 1),tail,add_zero,← basis_marginal a b h0 (v:ℂ)]
  by_cases hu : u≤0
  · have hs : s=0 := max_eq_right hu
    rw [hs]; simp
  · have hs : s=u := max_eq_left (le_of_not_ge hu)
    apply intervalIntegral.integral_congr
    intro t ht; rw [uIcc_of_le h0] at ht
    simp [f,hs,max_eq_left (sub_nonneg.mpr (hs ▸ ht.2)),Complex.ofReal_sub]

private theorem integral_list {α : Type} (L : List α) (f : α→ℝ→ℂ) (hc : ∀ t,Continuous (f t)) :
    (∫ x in (0:ℝ)..1,(L.map fun t => f t x).sum) = (L.map fun t => ∫ x in (0:ℝ)..1,f t x).sum := by
  have cont (l : List α) : Continuous (fun x => (l.map fun t => f t x).sum) := by
    induction l with
    | nil => exact continuous_const
    | cons t l ih => exact (hc t).add ih
  induction L with
  | nil => simp
  | cons t L ih =>
    simp only [List.map_cons,List.sum_cons]
    rw [intervalIntegral.integral_add ((hc t).intervalIntegrable _ _) ((cont L).intervalIntegrable _ _),ih]

private theorem eval_flatMap (L : List Term) (s z : ℂ) :
    evalQ (L.flatMap marginalTerms) s z = (L.map fun t => evalQ (marginalTerms t) s z).sum := by
  induction L with
  | nil => simp [evalQ]
  | cons t L ih => simpa only [List.flatMap_cons,evalQ,List.map_append,List.sum_append,List.map_cons,List.sum_cons] using congrArg (evalQ (marginalTerms t) s z + ·) ih

private theorem marginal_raw {n : ℕ} (x : V n) (hx : x∈Set.Icc (0:V n) 1) (i : Fin (n+1)) :
    (∫ t in (0:ℝ)..1,poly (n+1) Short.witness (i.insertNth (α:=fun _ => ℝ) t x)) =
      evalQ raw (max (1-∑ j,x j) 0:ℝ) (∑ j,(x j)^2:ℝ) := by
  let s := max (1-∑ j,x j) 0
  let v := ∑ j,(x j)^2
  have cn : Continuous (fun t : ℝ => i.insertNth (α:=fun _ => ℝ) t x) := by fun_prop
  unfold poly
  rw [integral_list Short.witness (fun (t : Term) (v : ℝ) => (t.2.2:ℂ)*basis t.1 t.2.1 1 (i.insertNth (α:=fun _ => ℝ) v x)) (fun t => (((continuous_basis _ _).comp
    (continuous_const.prodMk cn)).const_mul (t.2.2:ℂ)))]
  unfold raw; rw [eval_flatMap]
  congr 1; apply List.map_congr_left
  intro t ht
  have hdeg := AffineSieve.Transfer.witness_degrees t ht
  rw [intervalIntegral.integral_const_mul,marginal_basis (by omega : t.1≠0) x hx i,mul_sum]
  simp only [evalQ,marginalTerms,List.map_map,Function.comp_def]
  rw [← List.sum_toFinset _ List.nodup_range,List.toFinset_range]
  apply sum_congr rfl; intro j _
  push_cast; ring

private theorem marginal_tab {n : ℕ} (x : V n) :
    evalQ tab ((max (1-∑ j,x j) 0:ℝ):ℂ) ((∑ j,(x j)^2:ℝ):ℂ) =
      poly n (integrateNumerator 14 Short.witness) x / ((15:ℕ).factorial:ℂ) := by
  let s := ((max (1-∑ j,x j) 0:ℝ):ℂ)
  let z := ((∑ j,(x j)^2:ℝ):ℂ)
  have aux (L : List Term) : evalQ (L.map fun t => (t.1,t.2.1,(t.2.2:ℚ)/(15:ℕ).factorial)) s z =
      poly n L x / ((15:ℕ).factorial:ℂ) := by
    induction L with
    | nil => simp [evalQ,poly]
    | cons t L ih =>
      simp only [List.map_cons,evalQ,poly,List.sum_cons,add_div] at ih ⊢
      rw [ih]; congr 1
      push_cast; dsimp only [s,z,basis]; ring
  exact aux _

theorem actual_marginal {n : ℕ} (x : V n) (hx : x∈Set.Icc (0:V n) 1) (i : Fin (n+1)) :
    (∫ t in (0:ℝ)..1,(AffineSieve.Transfer.testF (i.insertNth (α:=fun _ => ℝ) t x):ℂ)) =
      poly n (integrateNumerator 14 Short.witness) x / ((15:ℕ).factorial:ℂ) := by
  simp_rw [sparse_eval]; rw [marginal_raw x hx i,raw_eq_tab,marginal_tab]

/-- The rational prime energy is the normalized sum of all 400 squared
Lebesgue marginals. The equality holds in each individual coordinate. -/
theorem sparse_cube_J (i : Fin 400) :
    (400:ℂ)*((400:ℕ).factorial:ℂ) *
      mean (fun x : V 399 => (∫ t in (0:ℝ)..1,(AffineSieve.Transfer.testF (i.insertNth (α:=fun _ => ℝ) t x):ℂ))^2) =
      (Short.normJ:ℂ) := by
  let L := integrateNumerator 14 Short.witness
  let D : ℂ := (15:ℕ).factorial
  have eq : mean (fun x : V 399 => (∫ t in (0:ℝ)..1,(AffineSieve.Transfer.testF (i.insertNth (α:=fun _ => ℝ) t x):ℂ))^2) =
      mean (fun x : V 399 => (poly 399 L x)^2)/D^2 := by
    unfold mean
    calc
      _ = ∫ x in Set.Icc (0:V 399) 1,(poly 399 L x)^2/D^2 := by
        apply setIntegral_congr_fun measurableSet_Icc; intro x hx
        change (∫ t in (0:ℝ)..1,(AffineSieve.Transfer.testF (i.insertNth t x):ℂ))^2 = _
        rw [actual_marginal x hx i,div_pow]
      _ = _ := integral_div _ _
  rw [eq,← Short.sparse_integral_J,← poly_square]
  · have fac : ((400:ℕ).factorial:ℂ)=(400:ℂ)*((399:ℕ).factorial:ℂ) := by
      exact_mod_cast Nat.factorial_succ 399
    rw [fac]; dsimp only [D,L]; ring
  · have h : (integrateNumerator 14 Short.witness).all (fun t => decide (t.2.2=0 ∨ 0<t.1)) = true := by
      set_option maxRecDepth 32768 in decide +kernel
    intro t ht hn; exact (of_decide_eq_true (List.all_eq_true.mp h t ht)).resolve_left hn

def realI : ℝ := mean (fun x : V 400 => (AffineSieve.Transfer.testF x)^2)
def realJ (i : Fin 400) : ℝ := mean (fun x : V 399 =>
  (∫ t in (0:ℝ)..1,AffineSieve.Transfer.testF (i.insertNth t x))^2)

theorem normalized_real_I : ((400:ℕ).factorial:ℝ)*realI = (Short.normI:ℝ) := by
  apply Complex.ofReal_injective
  simpa only [realI,mean,Complex.ofReal_mul,Complex.ofReal_natCast,Complex.ofReal_ratCast,
    ← Complex.ofReal_pow,integral_complex_ofReal] using sparse_cube_I

theorem normalized_real_J (i : Fin 400) :
    (400:ℝ)*((400:ℕ).factorial:ℝ)*realJ i = (Short.normJ:ℝ) := by
  apply Complex.ofReal_injective
  simpa only [realJ,mean,Complex.ofReal_mul,Complex.ofReal_ofNat,Complex.ofReal_natCast,
    Complex.ofReal_ratCast,intervalIntegral.integral_ofReal,← Complex.ofReal_pow,integral_complex_ofReal] using sparse_cube_J i

/-- The positive margin for the actual 400-dimensional Lebesgue integrals. -/
theorem continuous_margin :
    0<realI ∧ (20049/20000:ℝ)*realI < (489/2000:ℝ)*∑ i,realJ i := by
  have hI := normalized_real_I
  have Dpos : 0<((400:ℕ).factorial:ℝ) := by exact_mod_cast Nat.factorial_pos 400
  have pos : 0<(Short.normI:ℝ) := by exact_mod_cast Short.positive_direction.2
  have gg : (41/10:ℝ)*(Short.normI:ℝ)<(Short.normJ:ℝ) := by
    have H : (((41/10:ℚ)*Short.normI:ℚ):ℝ)<(Short.normJ:ℝ) := Rat.cast_lt.mpr Short.positive_direction.1
    push_cast at H
    exact H
  have eq (i : Fin 400) : realJ i=realJ 0 := by
    apply mul_left_cancel₀ (show (400:ℝ)*((400:ℕ).factorial:ℝ)≠0 by positivity)
    rw [normalized_real_J,normalized_real_J]
  have hsum : (∑ i,realJ i)=(400:ℝ)*realJ 0 := by
    calc
      _ = ∑ _ : Fin 400,realJ 0 := sum_congr rfl fun i _ => eq i
      _ = _ := by simp
  rw [hsum]
  rw [← hI] at pos gg
  rw [← normalized_real_J 0] at gg
  constructor
  · exact pos_of_mul_pos_right pos Dpos.le
  · apply lt_of_mul_lt_mul_left (a:=((400:ℕ).factorial:ℝ))
    · linarith only [gg]
    · exact Dpos.le
end
end Erdos287GapTheory.Maynard.Cube
